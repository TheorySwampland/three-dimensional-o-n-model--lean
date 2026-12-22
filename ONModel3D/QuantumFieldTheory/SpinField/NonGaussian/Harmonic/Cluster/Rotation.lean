module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle.Even

/-! For an arbitrary order, cluster two copies of the word. The even-order rotation theorem fixes the square, and continuity fixes the sign along the plane orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal shift)
open Half (observable observable_map observable_local observable_cont)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t C D K : ℝ}
  {k l r R : ℕ} {q : Fin k → Label} {b : Fin k → Fin 2}
  {x : Fin k → Site} {y : Fin l → Site} {X : Config 2 k} {Y : Config 2 l}
  {a d : Site}

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rotationPointEquiv planeRotation planeConfigRotation rotationConfigEquiv_apply
    planeRotation_orthogonal planeRotation_zero)
open Insertion (eval Tag)
variable [f.NeBot]

theorem join_limit (h : Limit.Joint ν η f v) (b : Fin k → Tag) (c : Fin l → Tag)
    (hx : Function.Injective X) (hy : Function.Injective Y) {β : Type*}
    {g : Filter β} {Z : β → Point 2} (hz : Tendsto (fun a => ‖Z a‖) g atTop) :
    Tendsto (fun a => eval ν f v (Fin.append b c)
      (Fin.append X (fun j => Z a + Y j))) g
      (𝓝 (eval ν f v b X * eval ν f v c Y)) := by
  have he {T : Type} (d : Tag → T) :
      d ∘ Fin.append b c = Fin.append (d ∘ b) (d ∘ c) := by
    funext j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j <;> simp
  simp only [eval,he]
  exact cluster h _ _ _ _ hx hy hz

omit [f.NeBot] in
theorem escape {A : Point 2} (hA : A ≠ 0) :
    Tendsto (fun r : ℝ => ‖r • A‖) atTop atTop := by
  have ha : Tendsto (fun r : ℝ => r*‖A‖) atTop atTop :=
    tendsto_id.atTop_mul_const (norm_pos_iff.mpr hA)
  refine ha.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]

theorem square (h : Limit.Joint ν η f v) (hη : 0 < η) (hη' : η < 1/8)
    (a : Fin k → Tag) (hx : Function.Injective X) {i j : Fin 3} (hij : i ≠ j) (θ : ℝ) :
    (eval ν f v a (planeConfigRotation i j hij θ X))^2 = (eval ν f v a X)^2 := by
  let T := rotationPointEquiv (planeRotation i j θ) (planeRotation_orthogonal hij θ)
  let A := Pair.axisPoint 1
  have hp : A ≠ 0 := Pair.axis_ne zero_lt_one
  have hq := (map_ne_zero_iff T T.injective).mpr hp
  have hu := join_limit h a a hx hx (escape hp)
  have hy := Angle.rotated_injective hij θ hx
  have hw := join_limit h a a hy hy (escape hq)
  rw [sq,sq]
  refine tendsto_nhds_unique hw (hu.congr' ?_)
  obtain ⟨M,hM⟩ := (large X).exists
  filter_upwards [(escape hp).eventually (eventually_gt_atTop (8*(M:ℝ)))] with r hr
  have hd := separate hx hx hM hM hr
  have he : planeConfigRotation i j hij θ (Fin.append X (fun l => r • A + X l)) =
      Fin.append (planeConfigRotation i j hij θ X)
        (fun l => r • T A + planeConfigRotation i j hij θ X l) := by
    funext l
    change T (Fin.append X (fun l => r • A + X l) l) = _
    refine Fin.addCases (fun m => ?_) (fun m => ?_) l
    · rw [Fin.append_left,Fin.append_left]; rfl
    rw [Fin.append_right,Fin.append_right,map_add,map_smul]
    rfl
  have hh := Angle.even h hη hη' (show Even (k+k) from ⟨k,rfl⟩) (Fin.append a a) hij θ hd
  rw [he] at hh
  exact hh.symm

omit [f.NeBot] in
theorem sign {G : ℝ → ℝ} (hc : Continuous G) (hh : ∀ t, G t ^ 2 = G 0 ^ 2) (t : ℝ) :
    G t = G 0 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hh t) with e|e
  · exact e
  have hz : 0 ∈ Set.range G := by
    rcases le_total 0 (G 0) with h|h
    · exact intermediate_value_univ t 0 hc ⟨by linarith,h⟩
    exact intermediate_value_univ 0 t hc ⟨h,by linarith⟩
  obtain ⟨s,hs⟩ := hz
  have hh' := hh s
  rw [hs,zero_pow (by decide : 2 ≠ 0)] at hh'
  rw [e,eq_zero_of_pow_eq_zero hh'.symm,neg_zero]

theorem plane (h : Limit.Joint ν η f v) (hη : 0 < η) (hη' : η < 1/8)
    (a : Fin k → Tag) (hx : Function.Injective X) {i j : Fin 3} (hij : i ≠ j) (θ : ℝ) :
    eval ν f v a (planeConfigRotation i j hij θ X) = eval ν f v a X := by
  let G := fun t => eval ν f v a (planeConfigRotation i j hij t X)
  have hc : Continuous G :=
    (Cartesian.continuous h (Insertion.charge ∘ a) (Insertion.color ∘ a)
      (S := {x | Function.Injective x}) fun _ he => he).comp_continuous
      (Critical.Rotation.continuous_config_angle hij X) (fun _ => Angle.rotated_injective hij _ hx)
  have hz : G 0 = eval ν f v a X := by
    have he : planeConfigRotation i j hij 0 X = X := by
      funext j
      simp [planeConfigRotation,rotationConfigEquiv_apply,planeRotation_zero hij]
    exact congrArg (eval ν f v a) he
  exact (sign hc (fun t => (square h hη hη' a hx hij t).trans
    (congrArg (· ^ 2) hz.symm)) θ).trans hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster
end
