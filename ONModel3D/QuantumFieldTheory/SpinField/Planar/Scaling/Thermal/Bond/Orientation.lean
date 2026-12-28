module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Line

/-! Recovering a common orientation from estimates on a line. A single
coarse approximation chooses a sign on each lattice. As the magnetic
test is refined, this sign must agree on the tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {u : ℕ → ℕ}
    (hS : IsRawField S) (f : RealTest) (hup : ∀ i, 0 < u i)

theorem strong_read (ν : State) (Q : FieldLaw 2) (F : Test) :
    Strong hS f hup (fun i => read ν hS f (reciprocal (u i) (hup i)) F) (probe Q F) := by
  intro ε hε
  exact ⟨F, by simpa only [sub_self, norm_zero] using hε,
    .of_forall fun _ => by simpa only [sub_self, norm_zero] using hε⟩

def Projective (x : ℕ → Vector ν) (v : Magnetic Q) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : Test, ‖v - probe Q F‖ < ε ∧ ∀ᶠ i in atTop,
    ∃ c : ℝ, |c| = 1 ∧ ‖c • x i - read ν hS f (reciprocal (u i) (hup i)) F‖ < ε

variable {hS f hup} {x : ℕ → Vector ν} {v : Magnetic Q}

/-- Two signs that are within two on a unit vector must coincide. -/
private theorem same_sign {x : Vector ν} {c d : ℝ} (hx : ‖x‖ = 1)
    (hc : |c| = 1) (hd : |d| = 1) (h : dist (c • x) (d • x) < 2) : c = d := by
  rcases abs_eq_abs.mp (hc.trans hd.symm) with he | he
  · exact he
  · rw [dist_eq_norm, ← sub_smul, norm_smul, hx, mul_one, Real.norm_eq_abs, he,
      show -d - d = -(2*d) by ring, abs_neg, abs_mul, hd, mul_one, abs_of_pos zero_lt_two] at h
    exact (lt_irrefl _ h).elim

theorem Projective.orient (h : Projective hS f hup x v) (hx : ∀ i, ‖x i‖ = 1)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) :
    ∃ c : ℕ → ℝ, (∀ i, |c i| = 1) ∧ Strong hS f hup (fun i => c i • x i) v := by
  let Y (F : Test) (i : ℕ) := read ν hS f (reciprocal (u i) (hup i)) F
  obtain ⟨F,hF,hF'⟩ := h (1/4) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hF'
  have hsign (i : ℕ) : ∃ c : ℝ, |c| = 1 ∧ (N ≤ i → ‖c • x i - Y F i‖ < 1/4) := by
    by_cases hi : N ≤ i
    · obtain ⟨c,hc,hc'⟩ := hN i hi
      exact ⟨c,hc,fun _ => hc'⟩
    · exact ⟨1,abs_one,fun h => (hi h).elim⟩
  choose c hc₁ hc₂ using hsign
  refine ⟨c,hc₁,fun ε hε => ?_⟩
  obtain ⟨G,hG,hG'⟩ := h (min (1/4) ε) (lt_min (by norm_num) hε)
  have hz : ‖probe Q F - probe Q G‖ < 1 := by
    rw [← dist_eq_norm]
    refine (dist_triangle _ v _).trans_lt ?_
    rw [dist_comm, dist_eq_norm, dist_eq_norm]
    linarith only [hF, (lt_min_iff.mp hG).1]
  have ht := ((strong_read hS f hup ν Q F).sub
    (strong_read hS f hup ν Q G)).norm hc
  refine ⟨G,(lt_min_iff.mp hG).2,?_⟩
  filter_upwards [eventually_ge_atTop N, hG', ht.eventually_lt_const hz] with i hi hj hk
  obtain ⟨d,hd,he⟩ := hj
  have heq : c i = d := by
    refine same_sign (hx i) (hc₁ i) hd ((dist_triangle4 _ (Y F i) (Y G i) _).trans_lt ?_)
    rw [dist_comm (Y G i), dist_eq_norm, dist_eq_norm, dist_eq_norm]
    change ‖Y F i - Y G i‖ < 1 at hk
    change ‖d • x i - Y G i‖ < min (1/4) ε at he
    linarith only [hc₂ i hi, hk, (lt_min_iff.mp he).1]
  rw [heq]
  exact (lt_min_iff.mp he).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
