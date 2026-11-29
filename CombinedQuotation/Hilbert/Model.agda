module CombinedQuotation.Hilbert.Model where

import Bimodal.Hilbert.Assemblies as Models
import CombinedQuotation as Q
import ChurchEncoding as I
import CombinedQuotation.Interactions as Mix
import SelfInterpreter as S
open import SystemF.Applicative using (systemF)
open import SystemF.Product using (products)

open Models systemF products Q.explicitQuotation I.quotation Mix.conversions I.fixedPoints S.`id public
