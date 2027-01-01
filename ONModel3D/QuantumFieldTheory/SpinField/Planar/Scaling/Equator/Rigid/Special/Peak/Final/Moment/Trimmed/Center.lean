module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Drift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the long-field and charged estimates at a common threshold.
The rate for the two tails may be different. -/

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

structure Center (F : Frame) (Y : Shell F.ν B G) (w : Window)
    (M a q p C l d e A E X K P α β : ℝ) (n : ℕ)
    (L ℓ : ℝ) (c x : Point 2) (ω : Point 2 → ℝ)
    (U Z η V : ℝ) (k m : ℕ) : Prop where
  basis : Basis F Y w M a q p C l d e A E X K P α β n L ℓ c x ω
  first : K ≤ U
  second : 4*L ≤ U
  third : high K P 1 L c x ≤ U
  rate : 0 < η
  power : (2*m:ℕ) ≤ (k:ℝ)*Y.η
  part : (2*m:ℕ) ≤ (k:ℝ)*α
  finish : (2*m:ℕ) ≤ (k:ℝ)*η
  tail : Long F w a (UnitPrice.profile F w ω) ω U η
  charge : Travel Y.η α n V
  cost : 1 ≤ V
  active : 0 < Z
  screen : ∀ g, Test 1 x g → 0 ≤ g →
    Screened F w (UnitPrice.profile F w ω) (UnitPrice.profile F (shrink w ℓ) ω) g ℓ Z (order k m)

namespace Center

variable (h : Center F Y w M a q p C l d e A E X K P α β n L ℓ c x ω U Z η V k m)
include h

theorem center (hg : Test 1 x g) (hn : 0 ≤ g) :
    Pair F Y w M a q p C l (Chart.price A) U X E (Y.P.C^2) ℓ Z (order k m)
      (UnitPrice.profile F w ω) (UnitPrice.profile F (shrink w ℓ) ω) g ω :=
  h.basis.pair hg hn h.first h.second h.active (h.screen _ hg hn)

theorem checked (i : Fin 3) :
    Test.Checks (linear F w (shrink w ℓ) a (UnitPrice.profile F w ω) (UnitPrice.profile F (shrink w ℓ) ω)
      ω i) x (V*bill Z*U^(degree n+2)/ℓ^m) := by
  intro g hg hn hv
  have hb := h.basis
  have hr := hb.ready
  have hh := h.center hg hn
  have hs := hr.remote _ _ _ _ hb.range ω g hb.shape hg hn 1
    (fun _ => (abs_one).le) i
  exact h.charge hh rfl hr.cap hr.bounded hg.compact hr.degree h.power h.part
    (fun R hR => hs R (h.third.trans hR))
    (fun R _ => hr.envelope hb.range hb.shape hg hn hv R) (hb.time_short hg hn hv hh.short)

theorem marked (hg : Test 1 x g) (i : Fin 3) :
    |endpoint F w a (UnitPrice.profile F w ω) ω g 1 i -
      endpoint F (shrink w ℓ) a (UnitPrice.profile F (shrink w ℓ) ω) ω g 1 i| ≤
      2*paidTotal Z (Inward.amount Y)*U^87/ℓ^m := by
  have hb := h.basis
  have ht : Test 1 x 0 := by
    refine ⟨?_,fun _ => by simp,fun _ _ => ?_⟩
    · exact fun _ hu => False.elim (hu rfl)
    simp only [Pi.zero_apply,sub_zero,abs_zero]
    positivity
  have hv := hb.target
  have hw := hb.ready.widths.field
  have hl := (log_le_iff_le_exp (zero_lt_one.trans_le hb.range.size)).mp hb.range.wide
  have he := exp_le_exp.mpr (show d ≤ 50*d by linarith only [hb.ready.epoch])
  have hh := (hl.trans (he.trans hw)).trans hb.ready.packet.edge
  exact endpoint_bound (h.center ht le_rfl) h.tail h.rate h.power h.finish hb.ready.drift hg
    (by linarith only [hv,h.second,hb.range.size])
    (by linarith only [hv,hh,hb.range.size]) i

end Center
end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
