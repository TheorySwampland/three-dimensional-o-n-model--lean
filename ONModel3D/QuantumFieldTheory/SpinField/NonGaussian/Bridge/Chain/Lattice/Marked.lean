module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Resolve

/-! Windowed limits of the words with one or two smeared marks, two smeared legs and one fixed double. The two marks may have overlapping supports, and so may the two legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open Harmonic (Label kernel)
open Harmonic.Limit (Joint)
open Harmonic.Spatial (point index point_dist Lift)
open Harmonic.Volume (major integrable_major)
open Qualification (amplitude amplitude_pos)
open Critical (mem_box_norm)
open scoped Topology
variable {ι : Type} {f : Filter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {η t M : ℝ} {L : ℕ} {a b ψ ψ' : Point 2 → ℝ} {F : Critical.Spacing → SpinConfiguration 2 → Field 2}
  {x : ι → Site} {X : Point 2}

/-- A converging site stays in a fixed range and keeps its distance from a separated profile. -/
theorem scene (hx : Tendsto (fun i => point (v i) (x i)) f (𝓝 X)) (ht : 0 < t) (L : ℕ) :
    ∃ L' : ℕ, ∀ᶠ i in f, x i ∈ box (L'*2^(v i)) ∧ (∀ w ∈ box (L*2^(v i)), w ∈ box (L'*2^(v i))) ∧
      ∀ w : Site, t ≤ dist (point (v i) w) X → t/2*(2:ℝ)^(v i) ≤ dist w (x i) := by
  obtain ⟨N,hN⟩ := exists_nat_ge (‖X‖+1)
  refine ⟨max L N,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hx (min (t/2) 1) (lt_min (half_pos ht) one_pos)] with i e₂
  have hp : (0:ℝ) < 2^(v i) := by positivity
  refine ⟨?_,fun w hw => mem_box_norm.mpr ((mem_box_norm.mp hw).trans
    (by exact_mod_cast Nat.mul_le_mul_right _ (le_max_left L N))),fun w hw => ?_⟩
  · have h₁ : ‖point (v i) (x i)‖ ≤ (max L N:ℕ) := by
      have h₂ := norm_sub_norm_le (point (v i) (x i)) X
      rw [← dist_eq_norm] at h₂
      have h₃ := e₂.trans_le (min_le_right _ _)
      have h₄ : (N:ℝ) ≤ (max L N:ℕ) := by exact_mod_cast le_max_right L N
      linarith only [h₂,h₃,h₄,hN]
    rw [Harmonic.Volume.snap_norm,div_le_iff₀ hp] at h₁
    exact mem_box_norm.mpr (h₁.trans_eq (by push_cast; rfl))
  · have h₁ := dist_triangle (point (v i) w) (point (v i) (x i)) X
    have h₂ := e₂.trans_le (min_le_left _ _)
    rw [← le_div_iff₀ hp,← point_dist]
    linarith only [h₁,h₂,hw]

/-- Two smeared positive doubles and two smeared negative legs against a fixed negative double. -/
def tripleLabel : Fin 4 ⊕ Unit → Label := Sum.elim ![.doublePlus,.doublePlus,.minus,.minus] fun _ => .doubleMinus

theorem triple_kernel (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (y : Fin 4 → Site) (z : Unit → Site) :
    kernel ν R tripleLabel (Sum.elim y z) =
      triple ν (y 0) (y 1) (z ()) (y 2) (y 3) / (amplitude ν R^3 * axial ν R) := by
  have h₁ : Harmonic.value ν tripleLabel (Sum.elim y z) = triple ν (y 0) (y 1) (z ()) (y 2) (y 3) := by
    rw [Harmonic.value,Harmonic.product,Fintype.prod_sum_type,Fin.prod_univ_four,Fintype.prod_unique,triple]
    change Dipole.corr ν (StatisticalMechanics.PhaseDiagram.XY.evaluation (y 0)^2 *
      StatisticalMechanics.PhaseDiagram.XY.evaluation (y 1)^2 *
      (StatisticalMechanics.PhaseDiagram.XY.evaluation (y 2))⁻¹ *
      (StatisticalMechanics.PhaseDiagram.XY.evaluation (y 3))⁻¹ *
      (StatisticalMechanics.PhaseDiagram.XY.evaluation (z ())^2)⁻¹) = _
    congr 1
    apply word_eq
    simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_inv]
    abel
  have h₂ : Harmonic.norm ν R tripleLabel = amplitude ν R^3 * axial ν R := by
    rw [Harmonic.norm,Harmonic.scale,Fintype.prod_sum_type,Fin.prod_univ_four,Fintype.prod_unique]
    change amplitude ν R*amplitude ν R*Real.sqrt (axial ν R)*Real.sqrt (axial ν R)*amplitude ν R = _
    rw [mul_assoc (amplitude ν R*amplitude ν R),Real.mul_self_sqrt (Threshold.axial_pos hν R).le]
    ring
  rw [kernel,h₁,h₂]

/-- The word with three marks on one chain converges, also for overlapping marks and overlapping legs. -/
theorem triple_limit_on {P : ℕ → Prop} [f.NeBot] (h : Joint ν η f v) (hw : Long.Profile.Scope ν η P)
    (hv : ∀ᶠ i in f, P (v i)) (hη : 0 < η) (hη' : η < 1/8)
    (ht : 0 < t) (hc : ∀ k, Continuous (![ψ,ψ',a,b] k))
    (hp : ∀ k, Bump (![ψ,ψ',a,b] k) M L) (hx : Tendsto (fun i => point (v i) (x i)) f (𝓝 X))
    (hs : ∀ j : Fin 2, ∀ Y, ![ψ,ψ'] j Y ≠ 0 → t ≤ dist Y X ∧
      ∀ k : Fin 2, ∀ Z, ![a,b] k Z ≠ 0 → t ≤ dist Y Z) :
    let p := ![ψ,ψ',a,b]
    Integrable (fun Y => weighted ν f v p tripleLabel (Sum.elim Y fun _ => X)) ∧
    Tendsto (fun i => smear ν (v i) p tripleLabel fun _ => x i) f
      (𝓝 (∫ Y, weighted ν f v p tripleLabel (Sum.elim Y fun _ => X))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f, ∀ᶠ Λ : Finset Site in atTop, ∀ z : Unit → ↥Λ, (∀ j, (z j).val = x i) →
      |reading Λ ν (v i) p tripleLabel z / Harmonic.norm ν (2^(v i)) (tripleLabel ∘ Sum.inr) -
        ∫ Y, weighted ν f v p tripleLabel (Sum.elim Y fun _ => X)| ≤ ε := by
  intro p
  have hν := h.free
  obtain ⟨L',hL⟩ := scene hx ht L
  obtain ⟨c,K,hc₀,hK,hu⟩ := unitary_on h hw hv hη hη' (half_pos ht) L'
  refine bounded_limit h hc hp tripleLabel (z := fun i _ => x i) (Z := fun _ => X) (fun _ => hx)
    (fun _ _ _ => rfl) (K := 4*K^3*(2*K+1)/c^2) (by positivity) ?_
  filter_upwards [hL,hu] with i ⟨hx₀,hin,hfar⟩ hU y hy
  have hq : (0:ℝ) < 2^(v i) := by positivity
  have hG : 0 < amplitude ν (2^(v i))^3*axial ν (2^(v i)) :=
    mul_pos (pow_pos (amplitude_pos hν _) 3) (Threshold.axial_pos hν _)
  rw [triple_kernel hν,div_le_iff₀ hG]
  have hbox (k : Fin 4) : y k ∈ box (L'*2^(v i)) := hin _ ((hp k).lattice (hy k))
  have hd (j k : Fin 2) (hj : ![ψ,ψ'] j (point (v i) (y (j.castAdd 2))) ≠ 0)
      (hk : ![a,b] k (point (v i) (y (k.natAdd 2))) ≠ 0) :
      t/2*(2:ℝ)^(v i) ≤ dist (y (j.castAdd 2)) (y (k.natAdd 2)) := by
    have h₁ := (hs j _ hj).2 k _ hk
    rw [point_dist,le_div_iff₀ hq] at h₁
    exact (mul_le_mul_of_nonneg_right (half_le_self ht.le) hq.le).trans h₁
  refine hU.triple_le hν hc₀ hK (hbox 0) (hbox 1) hx₀ (hbox 2) (hbox 3) fun z hz => ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨hfar _ (hs 0 _ (hy 0)).1,hfar _ (hs 1 _ (hy 1)).1⟩
  · exact ⟨hd 0 0 (hy 0) (hy 2),hd 1 0 (hy 1) (hy 2)⟩
  · exact ⟨hd 0 1 (hy 0) (hy 3),hd 1 1 (hy 1) (hy 3)⟩

theorem triple_limit [f.NeBot] (h : Joint ν η f v) (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hη : 0 < η) (hη' : η < 1/8) (ht : 0 < t) (hc : ∀ k, Continuous (![ψ,ψ',a,b] k))
    (hp : ∀ k, Bump (![ψ,ψ',a,b] k) M L) (hx : Tendsto (fun i => point (v i) (x i)) f (𝓝 X))
    (hs : ∀ j : Fin 2, ∀ Y, ![ψ,ψ'] j Y ≠ 0 → t ≤ dist Y X ∧
      ∀ k : Fin 2, ∀ Z, ![a,b] k Z ≠ 0 → t ≤ dist Y Z) :
    let p := ![ψ,ψ',a,b]
    Integrable (fun Y => weighted ν f v p tripleLabel (Sum.elim Y fun _ => X)) ∧
    Tendsto (fun i => smear ν (v i) p tripleLabel fun _ => x i) f
      (𝓝 (∫ Y, weighted ν f v p tripleLabel (Sum.elim Y fun _ => X))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f, ∀ᶠ Λ : Finset Site in atTop, ∀ z : Unit → ↥Λ, (∀ j, (z j).val = x i) →
      |reading Λ ν (v i) p tripleLabel z / Harmonic.norm ν (2^(v i)) (tripleLabel ∘ Sum.inr) -
        ∫ Y, weighted ν f v p tripleLabel (Sum.elim Y fun _ => X)| ≤ ε :=
  triple_limit_on h (Long.Profile.Scope.of_vanishing h.free hF hW hη hη') h.selected
    hη hη' ht hc hp hx hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
