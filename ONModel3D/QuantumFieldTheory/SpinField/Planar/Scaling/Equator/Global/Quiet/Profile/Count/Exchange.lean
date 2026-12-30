module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound
import Mathlib.Tactic.Ring

/-! In the difference of two holes the scalar and the magnetic leg
can trade places. Both positions use the coefficient defined with
the magnetic leg at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count

open NonGaussian Stress.Fixed
open Window.Ramp.Budget.Plan.Scale
open Selection.Observation.Estimate.Single (spin)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift shift_zero)
open Current.Lattice.Sector (box_real)

def annulus (r : ℕ) := box (2048*r) \ box (20*r)

def layer (r : ℕ) (w : Site → ℝ) (X : Observable) :=
  ∑ z ∈ annulus r, w z • shift z X

def opposite (r : ℕ) (w : Site → ℝ) (X : Observable) (i : Fin 2) :=
  ∑ z ∈ annulus r, w z • (X * shift (-z) (spin i))

def charge (r : ℕ) (w : Site → ℝ) (X : Observable) :=
  ∑ z ∈ annulus r, |w z| * prediction X r

variable {ν : State} {α C : ℝ} {r : ℕ} {X : Observable} {z : Site} {w : Site → ℝ}

theorem mem_annulus : z ∈ annulus r ↔ z ∈ box (2048*r) ∧ 20*(r:ℝ) < ‖z‖ := by
  rw [annulus,Finset.mem_sdiff,box_real (n := 20*r),not_le]
  simp only [Nat.cast_mul,Nat.cast_ofNat]

theorem charge_nonneg (r : ℕ) (w : Site → ℝ) (X : Observable) : 0 ≤ charge r w X :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (prediction_nonneg ..)

theorem Axis.layer_bound (a : Axis ν α C) :
    ∃ B > (0:ℝ), ∀ {r : ℕ} (w : Site → ℝ) {X : Observable}, 1 ≤ r →
      IsScalarProbe X → DependsOn X (box r : Set Site) →
      Local ν α (4096*r) (layer r w X) (B * charge r w X) := by
  obtain ⟨B,hB,h⟩ := a.shell
  exact ⟨B,hB,fun {r} w {X} hr hx hs => h (annulus r) id w (fun _ => X) hr
    (fun _ hz => (mem_annulus.mp hz).1) (fun _ hz => (mem_annulus.mp hz).2)
    (fun _ _ => hx) (fun _ _ => hs)⟩

theorem Axis.layer_beta (a : Axis ν α C) (hr : 1 ≤ r) (hx : IsScalarProbe X)
    (hs : DependsOn X (box r : Set Site)) (w : Site → ℝ) :
    beta ν (layer r w X) = ∑ z ∈ annulus r, w z * beta ν (shift z X) := by
  have hu (z : Site) (hz : z ∈ annulus r) := scalar_shift hr (mem_annulus.mp hz).1 hs hx
  unfold layer
  rw [a.beta_sum _ (fun z hz => (hu z hz).smul (w z))]
  exact Finset.sum_congr rfl fun z hz => a.beta_smul (hu z hz) _

private theorem exchange_eq (a : Axis ν α C) (hr : 1 ≤ r) (hx : IsScalarProbe X)
    (hs : DependsOn X (box r : Set Site)) (w : Site → ℝ) (i : Fin 2) :
    opposite r w X i - beta ν (layer r w X) • spin i =
      ∑ z ∈ annulus r, w z • (shift (-z) (mark (shift z X) i) - beta ν (shift z X) • spin i) := by
  rw [opposite,a.layer_beta hr hx hs,Finset.sum_smul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he : shift (-z) (mark (shift z X) i) = X * shift (-z) (spin i) := by
    change shift (-z) (shift z X) * shift (-z) (spin i) = _
    rw [shift_shift,neg_add_cancel,shift_zero]
  rw [he,smul_sub,smul_smul]

theorem Axis.exchange (a : Axis ν α C) :
    ∃ B > (0:ℝ), ∃ c : ℕ, 16 ≤ c ∧ ∀ {r R : ℕ} (w : Site → ℝ) {X : Observable},
      1 ≤ r → c*(4096*r) ≤ R → IsScalarProbe X → DependsOn X (box r : Set Site) →
      ∀ i, prediction (opposite r w X i - beta ν (layer r w X) • spin i) R ≤
        B * charge r w X * leg ν R * Selection.Observation.Estimate.Single.gain α (4096*r) R := by
  obtain ⟨B,hB,h⟩ := a.shifted
  obtain ⟨D,hD,c,hc,hp⟩ := a.push
  refine ⟨D*B,mul_pos hD hB,c,hc,?_⟩
  intro r R w X hr hR hx hs i
  let F (z : Site) := w z • (shift (-z) (mark (shift z X) i) - beta ν (shift z X) • spin i)
  have hf (z : Site) : IsBoundedObservable (F z) := by
    have hb : IsBoundedObservable (shift (-z) (mark (shift z X) i)) :=
      (mark_bound (X := shift z X) (hx.bounded.translate z) i).translate (-z)
    have hi : IsBoundedObservable (spin i) := coordinate_bounded 0 i
    exact (hb.sub (hi.smul _)).smul _
  rw [exchange_eq a hr hx hs]
  refine (prediction_finsetSum_le R F hf (annulus r)).trans ?_
  rw [charge,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun z hz => ?_
  obtain ⟨hu,hd⟩ := mem_annulus.mp hz
  have hv : -z ∈ box (4096*r) := by
    rw [box_real,norm_neg]
    exact (box_real.mp hu).trans (Nat.cast_le.mpr (by omega))
  have h₁ := hp (by omega : 1 ≤ 4096*r) hR hv (h hr hu hd hx hs) i
  unfold F
  rw [prediction_smul]
  exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count
end
