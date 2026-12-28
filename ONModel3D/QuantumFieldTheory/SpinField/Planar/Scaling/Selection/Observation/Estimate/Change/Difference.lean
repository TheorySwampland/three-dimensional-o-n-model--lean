module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Endpoint

/-! # Both displaced endpoints at a fixed mirror -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid (Law)
open Displacement
open Displacement renaming central → derivative
open Shell (mirror)

variable {ν : Law} {X Y : Observable} {w l j r s : ℕ} {m t B J K H I ε : ℝ}

/-- Difference of two physical averages, before cell normalization. -/
def increment (X Y : Observable) (l j : ℕ) : Observable :=
  Displacement.average (box l) id X - Displacement.average (box j) id Y

theorem Endpoint.initial (hx : Endpoint ν X w l m t B) (hy : Endpoint ν Y w j m t B)
    (hr : 2*w < r) :
    prediction (derivative 0 (increment X Y l j)) r ≤ 48 * B / (m * t^8) := by
  rw [increment, central_sub]
  exact ((predict_sub (central_bounded hx.bounded _) (central_bounded hy.bounded _) r).trans
    (add_le_add (hx.gradient r hr) (hy.gradient r hr))).trans_eq (by ring)

theorem Endpoint.initial_mean (hx : Endpoint ν X w l m t B) (hy : Endpoint ν Y w j m t B)
    (hr : 2*w < r) :
    prediction (increment X Y l j) r ≤ 4 * B :=
  ((predict_sub hx.bounded hy.bounded r).trans (add_le_add
    (hx.mean r hr) (hy.mean r hr))).trans_eq (by ring)

theorem Endpoint.difference (hx : Endpoint ν X w l m t B) (hy : Endpoint ν Y w j m t B)
    (hν : IsFreeBoundaryState betaChi ν) (hJ : 0 < J) (hb : Wall ν J)
    (hm : 0 < m) (ht : 0 < t) (ht' : t ≤ 1)
    (hw : m*t ≤ w) (hs : 20*w ≤ s) :
    mirror ν (increment X Y l j) s ≤ mirror ν (X - Y) s +
      3072 * Displacement.rate * J * B * t^4 := by
  have h₀ := hx.error hν hJ hb hm ht ht' hw hs
  have h₁ := hy.error hν hJ hb hm ht ht' hw hs
  have hu := hx.support.enlarge (by omega : w ≤ s)
  have hv := hy.support.enlarge (by omega : w ≤ s)
  have he := hu.sub ((hx.inBox hν).enlarge (by omega : 2*w ≤ s))
  have hf := hv.sub ((hy.inBox hν).enlarge (by omega : 2*w ≤ s))
  have hb' := (Displacement.sub_le hν (hu.sub hv) (he.sub hf)).trans
    (add_le_add le_rfl ((Displacement.sub_le hν he hf).trans (add_le_add h₀ h₁)))
  refine le_trans (le_of_eq ?_) (hb'.trans_eq (by ring))
  exact congrArg (fun Z => mirror ν Z s) (by unfold increment; abel)

def shiftPrice (J K H : ℝ) : ℝ := H + 3072 * Displacement.rate * J * K

theorem Endpoint.mirror_le (hx : Endpoint ν X w l m t (K*I))
    (hy : Endpoint ν Y w j m t (K*I))
    (hν : IsFreeBoundaryState betaChi ν) (hJ : 0 < J) (hb : Wall ν J)
    (hm : 0 < m) (ht : 0 < t) (ht' : t ≤ 1) (hK : 0 ≤ K) (hI : 0 ≤ I)
    (hw : m*t ≤ w) (hs : 20*w ≤ s) {P : ℝ} (hp : t^4 ≤ P)
    (hf : mirror ν (X-Y) s ≤ H * I * P) :
    mirror ν (increment X Y l j) s ≤ shiftPrice J K H * I * P := by
  have he := hx.difference hy hν hJ hb hm ht ht' hw hs
  have hr := Displacement.rate_pos
  exact (he.trans (add_le_add hf (mul_le_mul_of_nonneg_left hp (by positivity)))).trans_eq
    (by unfold shiftPrice; ring)

theorem gradient_mirror (hν : IsFreeBoundaryState betaChi ν)
    (hx : InBox ν r X) (hr : 0 < r) (hs : 2*r ≤ s) {P : ℝ}
    (hf : mirror ν X (s/2) ≤ H * I * P) :
    mirror ν (derivative 0 X) s ≤ 4 * stepCost * H * I / s * P := by
  have hg := centralWord_half hν hx [0] (by omega : r ≤ s/2) (by simp; omega)
  simp only [List.length_singleton,Nat.cast_one,mul_one,pow_one,centralWord] at hg
  have hstep := stepCost_pos
  exact (hg.trans (mul_le_mul_of_nonneg_left hf (by positivity))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
