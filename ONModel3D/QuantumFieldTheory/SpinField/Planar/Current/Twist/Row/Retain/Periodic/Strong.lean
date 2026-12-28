module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result

/-! On any fixed lattice region all the strong input inequalities
hold up to an arbitrary error in a sufficiently large periodic box.
No constraint on the residual radii other than the upper bound
enters these estimates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic

open Filter StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube)
open NonGaussian Bridge Bridge.Arm
open NonGaussian.Threshold (free_at_chi)
open Relative.Weak (State)
open Dipole (corr)
open Prediction (region)
open Region (place)
open XY (evaluation)

variable {P : Side} {o : Cube P} {m : ℕ} {A : Finset Site} {δ : ℝ}
    {x y u v : Site} {X Y : List Site}

theorem Uniform.pair (h : Uniform o A m δ) (hm : 1 ≤ m) (hx : x ∈ A) (hy : y ∈ A) :
    Reading o δ (evaluation x / evaluation y) := by
  simpa only [labels_cons,labels_nil,mul_one] using
    h [x] hm (by simp [hx]) [y] hm (by simp [hy])

theorem Uniform.four (h : Uniform o A m δ) (hm : 2 ≤ m)
    (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv : v ∈ A) :
    Reading o δ (evaluation x * evaluation y / (evaluation u * evaluation v)) := by
  simpa only [labels_cons,labels_nil,mul_one] using h [x,y] hm (by simp [hx,hy])
    [u,v] hm (by simp [hu,hv])

theorem Uniform.source (h : Uniform o A (2*m+2) δ)
    (hX : X.length + Y.length ≤ m) (hs : ∀ z ∈ X++Y, z ∈ A)
    (hu : u ∈ A) (hv : v ∈ A) : Reading o δ (Relative.Weak.source X Y u v) := by
  have hx (z : Site) (hz : z ∈ X) : z ∈ A := hs z (List.mem_append_left _ hz)
  have hy (z : Site) (hz : z ∈ Y) : z ∈ A := hs z (List.mem_append_right _ hz)
  have he : Relative.Weak.source X Y u v = labels (X++X) / labels ((Y++Y)++[u,v]) := by
    rw [Relative.Weak.source,div_pow]
    simp only [Dipole.Label.labels_append,labels_cons,labels_nil,mul_one,sq,
      div_mul_eq_div_div]
  rw [he]
  refine h _ (by simp only [List.length_append]; omega) ?_ _
    (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) ?_
  · intro z hz
    exact hx z ((List.mem_append.mp hz).elim id id)
  intro z hz
  rcases List.mem_append.mp hz with hh|hh
  · exact hy z ((List.mem_append.mp hh).elim id id)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl
  · exact hu
  exact hv

theorem strong (s : ℕ) (hd : 0 < δ) :
    ∀ᶠ P : Side in atTop, ∀ o : Cube P, ∀ z : Site, ∀ q : Cube P → ℝ, q ≤ 1 →
      Retain.Weak.Strong law (State.ofGraph (Region.graph P) q (place o)) (region z s) δ := by
  let m := ⌈δ⁻¹⌉₊
  filter_upwards [words s (2*m+2) hd] with P hp o z q hq
  have h := hp o z
  constructor
  · intro a ha b hb
    rw [State.pair,← Dipole.corr_dipole free_at_chi]
    exact (h.pair (by omega) ha hb).upper hq
  · intro a ha b hb c hc
    rw [State.visit,sq]
    exact (h.four (by omega) ha ha hb hc).upper hq
  intro X Y hxy hs u hu v hv
  have hm : X.length + Y.length ≤ m := Nat.cast_le.mp (hxy.trans (Nat.le_ceil _))
  exact (h.source hm hs hu hv).upper hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic
