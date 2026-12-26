module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Setup

/-! The lattice sites can move along an arbitrary filter with diverging
mesh index. Only the limiting list needs to have distinct positions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate

open Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open Gram (physical g f)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

theorem moving (h : Quad.Data ν S z μ Δ α) {ι : Type*} {L : Filter ι} {k : ι → ℕ}
    (hk : Tendsto k L atTop) {p n : List (Point 2)} {X : ι → Point 2 → Point 2}
    (hi : (p ++ n).Nodup) (hx : ∀ a ∈ p ++ n, Tendsto (fun i => X i a) L (𝓝 a)) :
    Tendsto (fun i => Gram.read ν z (k i) (p.map (X i)) (n.map (X i))) L
      (𝓝 (physical ν z p n)) := by
  rw [physical, Cloud.joint_of_nodup h.toInput h.grid hi]
  have hj := (tendsto_add_atTop_nat 3).comp hk
  have ht := Spot.tendsto_list_read h.toInput hi hj
    (x := fun i => Quad.site (k i) ∘ X i)
    (fun a ha => Harmonic.Spatial.grid_limit hj (hx a ha))
  simpa only [Gram.read, Gram.lattice, Sample.step, List.length_map, List.map_map,
    Function.comp_apply] using ht

theorem moving_g (h : Quad.Data ν S z μ Δ α) {ι : Type*} {L : Filter ι} {k : ι → ℕ}
    (hk : Tendsto k L atTop) {x y : Point 2} {X Y : ι → Point 2} (hi : x ≠ y)
    (hx : Tendsto X L (𝓝 x)) (hy : Tendsto Y L (𝓝 y)) :
    Tendsto (fun i => g (Gram.read ν z (k i)) (X i) (Y i)) L (𝓝 (powerKernel Δ x y)) := by
  classical
  let Z (i : ι) (a : Point 2) := if a = x then X i else Y i
  have hz : ∀ a ∈ [x] ++ [y], Tendsto (fun i => Z i a) L (𝓝 a) := by
    simp [Z, hi.symm, hx, hy]
  simpa only [g, Z, List.map_cons, List.map_nil, ite_true, ite_eq_right hi.symm,
    physical, Cloud.joint_pair h.toInput h.grid h.unit hi] using
    moving h hk (p := [x]) (n := [y]) (X := Z) (by simp [hi]) hz

theorem moving_f (h : Quad.Data ν S z μ Δ α) {ι : Type*} {L : Filter ι} {k : ι → ℕ}
    (hk : Tendsto k L atTop) {P Q : Pair} {A B : ι → Pair}
    (hi : [P.1,P.2,Q.1,Q.2].Nodup) (ha : Tendsto A L (𝓝 P)) (hb : Tendsto B L (𝓝 Q)) :
    Tendsto (fun i => f (Gram.read ν z (k i)) (A i) (B i)) L
      (𝓝 (Quad.F ν z P.1 P.2 Q.1 Q.2)) := by
  classical
  let X (i : ι) (a : Point 2) := if P.1 = a then (A i).1 else if P.2 = a then (A i).2
    else if Q.1 = a then (B i).1 else (B i).2
  have hn := hi
  simp at hn
  have hx : ∀ a ∈ [P.1,P.2] ++ [Q.1,Q.2], Tendsto (fun i => X i a) L (𝓝 a) := by
    simp [X, hn]
    exact ⟨ha.fst_nhds, ha.snd_nhds, hb.fst_nhds, hb.snd_nhds⟩
  simpa [f, X, hn, Quad.F, physical] using
    moving h hk (p := [P.1,P.2]) (n := [Q.1,Q.2]) (X := X) hi hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate
