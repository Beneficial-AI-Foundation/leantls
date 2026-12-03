# Privacy

## What is proved here

Nothing yet: this folder has no specs.

## Open obligations (wanted, not proved)

- **Nothing is written to disk.** `tlsget` and `lbrowse` read the system's root certificates
  (or `$SSL_CERT_FILE`) and, for the server, the certificate and key files; they are not meant to
  write any file. No spec states this.
- **Data goes only to the server the user asked for.** No spec states that the request and the
  page are exchanged only with the named host (and the hosts `lbrowse` is redirected to), and only
  encrypted, except for plain `http://` URLs, which `lbrowse` marks as unencrypted.
- **Keys are not reused or leaked.** No spec states that ephemeral X25519/P-256 secrets and traffic
  keys stay inside the connection.

These are properties of the IO code (`Client.lean`, `Server.lean`, `LeanBrowse/Http.lean`), which
has no specs today.
