import LeanTLSSpec.SECONDARY_SPECS.Rfc9846
import LeanTLSSpec.SECONDARY_SPECS.ServerSide
import LeanTLSSpec.SECONDARY_SPECS.Engine
import LeanTLSSpec.SECONDARY_SPECS.Primitives
import LeanTLSSpec.SECONDARY_SPECS.ConstantTime
import LeanTLSSpec.SECONDARY_SPECS.Rfc9846Changes
import LeanTLSSpec.SECONDARY_SPECS.Mathematics
import LeanTLSSpec.SECONDARY_SPECS.Browser
import LeanTLSSpec.SPECS_FOR_HUMANS.«Privacy & Security».Encryption
import LeanTLSSpec.SPECS_FOR_HUMANS.«Privacy & Security».ServerAuthentication
import LeanTLSSpec.SPECS_FOR_HUMANS.«Privacy & Security».Certificates
import LeanTLSSpec.SPECS_FOR_HUMANS.«Privacy & Security».KeyExchange
import LeanTLSSpec.SPECS_FOR_HUMANS.«Privacy & Security».ConstantTime
import LeanTLSSpec.SPECS_FOR_HUMANS.«Privacy & Security».KeyLimits
import LeanTLSSpec.SPECS_FOR_HUMANS.«Privacy & Security».ServerKeys
import LeanTLSSpec.SPECS_FOR_HUMANS.«Privacy & Security».Browser
import LeanTLSSpec.SPECS_FOR_HUMANS.Stability.ErrorHandling
import LeanTLSSpec.SPECS_FOR_HUMANS.Stability.Limits
import LeanTLSSpec.SPECS_FOR_HUMANS.Stability.Engine
import LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.ClientHandshake
import LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.ServerHandshake
import LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.RecordLayer
import LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.KeySchedule
import LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.Cryptography
import LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.Browser
/-!
# LeanTLSSpec: what LeanTLS promises (SPECS)

Primary specs (shown on veriapps.org, listed in `specs.csv`) are in `SPECS_FOR_HUMANS`, one
folder per category; the secondary specs they are made of are in `SECONDARY_SPECS`. This
library imports the implementation (CODE) and nothing from PROOFS.
-/
