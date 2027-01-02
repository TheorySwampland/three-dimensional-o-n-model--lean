module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.AnyOrder
import Mathlib.Analysis.Analytic.CPolynomial

/-! All retained arm lengths can be tested on one filter. A fixed signed
offset from the inner end stays on the common observation window, even
if the offset puts a short arm in the future. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Finset Network
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open scoped Classical Topology Ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : Type} {F : Frame κ}
open Asymptotics Meet Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Filter ℕ} {w J : ℕ → ℝ}
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    {p : Family ℕ X (Table.Map F.Tone)}

def along (g : Filter ℕ) (w : ℕ → ℝ) (b : ℕ) : Filter (ℕ × ℕ) :=
  Filter.comap Prod.fst g ⊓ Filter.principal {z | z.2 < 2 * depth w b z.1}

theorem along_iff {b : ℕ} {P : ℕ × ℕ → Prop} :
    (∀ᶠ z in along g w b, P z) ↔ ∀ᶠ s in g, ∀ l < 2 * depth w b s, P (s,l) := by
  rw [along,eventually_inf_principal,eventually_comap]
  constructor
  · exact fun h => h.mono fun s hs l hl => hs (s,l) rfl hl
  intro h
  filter_upwards [h] with s hs z hz
  subst s
  exact hs z.2

theorem lag_limit (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hn : (fun s => w (s+1)) =O[g] w) (b k : ℕ) (t : ℤ) :
    Tendsto (fun z : ℕ × ℕ => move (t - (((z.2+1)*k : ℕ) : ℤ)) z.1) (along g w b) g := by
  intro A hA
  apply along_iff.mpr
  filter_upwards [Lag.Ordinary.previous hw hJ (show ∀ᶠ s in g, s ∈ A from hA),
    lag_window hw hJ hn b (2*k+t.natAbs)] with s hs hr l hl
  let d := depth w b s
  have hd : 0 < d := by change l < 2*d at hl; omega
  have h₁ : (l+1)*k ≤ d*(2*k) := by
    rw [← Nat.mul_assoc,Nat.mul_comm d 2]
    exact Nat.mul_le_mul_right _ hl
  have h₂ : t.natAbs ≤ d*t.natAbs := Nat.le_mul_of_pos_left _ hd
  refine hs _ (hr _ ?_).1
  change (t - (((l+1)*k : ℕ) : ℤ)).natAbs ≤ d*(2*k+t.natAbs)+1
  rw [Nat.mul_add]
  omega

theorem sample_analytic (p : Family ℕ X (Table.Map F.Tone)) (s n : ℕ) (t : ℤ) :
    AnalyticAt ℝ (fun z => Lag.Clock.sample R p s n z t) 0 := by
  let a := Lag.Clock.signed R p t s
  change AnalyticAt ℝ (fun z => ∑ i ∈ Finset.range (n+1), a i (fun _ => z)) 0
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact (a i).analyticAt.comp (f := fun z : X => fun _ : Fin i => z)
    (AnalyticAt.pi (f := fun _ : Fin i => id) fun _ => analyticAt_id)

theorem sample_origin (p : Family ℕ X (Table.Map F.Tone)) (s n : ℕ) (t : ℤ) :
    Lag.Clock.sample R p s n 0 t = origin (p (move t s)) := by
  rw [Lag.Clock.sample,partialSum_zero,Lag.Clock.signed,origin_comp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
