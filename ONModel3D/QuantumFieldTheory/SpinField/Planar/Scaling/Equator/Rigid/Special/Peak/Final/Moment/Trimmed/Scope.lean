module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Controlled
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The shorter test uses the same small radii and the same
exchange estimate as the original lattice insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)


namespace Trimmed

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
open Equator.Quiet.Profile.Insertion (CompactSource)
open QFTInfra.Foundation (Point)

variable {F : Frame} {w v : Window} {f f' g ω : Point 2 → ℝ} {J : Site → ℝ}
    {i : Fin 3} {a C K p D : ℝ}
open Source.Expansion (affine)
open Source.Insertion (coefficient)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero)

variable {R E ℓ M H U Z α L q B l e : ℝ} {z : Site} {n j m k : ℕ}
    {c x : Point 2}

open Source.Cloud (leg)
open Source.Insertion (cov)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G}
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {ψ : RealTest}
    {O : Set (FieldLaw 2)} {N : ℕ} {W b t u : ℝ}

open Guard (Scope)
open Moment.Trial (Tails)

variable {mode : Endpoint.Mode}

open UnitPrice (Ready high)
variable {X A d β η P T V N₀ : ℝ} {b' : Point 2 → ℝ}

variable (h : Basis F Y w M a q p C l d e A E X K P α β n L ℓ c x ω)
include h

namespace Basis

theorem smaller (hg : Test 1 x g) (hn : 0 ≤ g) (hk : K ≤ U) (hl : L ≤ U) :
    Scope F Y (shrink w ℓ) M a q p C l (Chart.price A) U X E (Y.P.C^2)
      (UnitPrice.profile F (shrink w ℓ) ω) g ω := by
  have hs := h.ready.scope h.range h.shape hg hn hk (h.center.trans hl)
    (by rw [one_rpow]; exact h.ready.one.trans hk)
  refine ⟨h.ready.packet.shrink h.large h.outer,hs.pos,hs.amp,
    Chart.perturb h.ready.optics h.shape h.range h.large h.ready.room hg hn,?_,
    hs.resources,hs.exchange⟩
  intro R hr
  exact ⟨fun z hz => (hs.length R hr).bounds z
    (hz.trans (mul_le_mul_of_nonneg_left h.outer (by norm_num)))⟩

theorem pair (hg : Test 1 x g) (hn : 0 ≤ g) (hk : K ≤ U) (hl : 4*L ≤ U)
    (hZ : 0 < Z)
    (he : Screened F w (UnitPrice.profile F w ω) (UnitPrice.profile F (shrink w ℓ) ω) g ℓ Z j) :
    Pair F Y w M a q p C l (Chart.price A) U X E (Y.P.C^2) ℓ Z j
      (UnitPrice.profile F w ω) (UnitPrice.profile F (shrink w ℓ) ω) g ω := by
  have hi : L ≤ U := by linarith only [hl,h.range.size]
  exact ⟨h.ready.scope h.range h.shape hg hn hk (h.center.trans hi)
    (by rw [one_rpow]; exact h.ready.one.trans hk),h.smaller hg hn hk hi,h.radius,h.outer,
    (mul_le_mul_of_nonneg_left h.length (by norm_num : (0:ℝ) ≤ 4)).trans hl,hZ,he⟩

theorem time_short (hg : Test 1 x g) (hn : 0 ≤ g) (hs : Test.Narrow g)
    (ht : Scope F Y (shrink w ℓ) M a q p C l (Chart.price A) U X E (Y.P.C^2)
      (UnitPrice.profile F (shrink w ℓ) ω) g ω) : SeriesOn ht := by
  intro R _
  obtain ⟨_,hh,-⟩ := h.ready.packet.common
  exact Trial.envelope (hg.window hn hs hh.ready h.ready.base
    (Trial.source_zero ht.data)).patch rfl

end Basis
end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
