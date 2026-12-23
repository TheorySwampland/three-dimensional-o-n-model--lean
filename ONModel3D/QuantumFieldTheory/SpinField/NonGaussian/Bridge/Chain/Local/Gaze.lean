module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster.Result

/-! Limits of words with some labels smeared against leg windows and the others at fixed points. Convergence along moving sites gives continuity in the fixed points. The limits are additive in every window and invariant under common translations and rotations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic (Label kernel kernel_nonneg)
open Harmonic.Limit (Joint value sample)
open Harmonic.Spatial (point index Lift grid_limit point_add)
open scoped Topology
variable {κ l ι : Type} [Fintype κ] [Fintype l] {U : Ultrafilter ι} {v : ι → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {p : κ → Point 2 → ℝ} {q : κ ⊕ l → Label}
  {Z : l → Point 2} {O : Set (l → Point 2)}

/-- The limit of a word with the windows p and fixed points Z. -/
def gaze (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ι) (v : ι → ℕ) (p : κ → Point 2 → ℝ)
    (q : κ ⊕ l → Label) (Z : l → Point 2) : ℝ := ∫ X, weighted ν (U:Filter ι) v p q (Sum.elim X Z)

/-- The word converges along all sites which tend to points of the set O. -/
structure Good (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ι) (v : ι → ℕ)
    (p : κ → Point 2 → ℝ) (q : κ ⊕ l → Label) (O : Set (l → Point 2)) : Prop where
  distinct : ∀ Z ∈ O, Function.Injective Z
  integrable : ∀ Z ∈ O, Integrable fun X => weighted ν (U:Filter ι) v p q (Sum.elim X Z)
  limit : ∀ Z ∈ O, ∀ z : ι → l → Site, Lift (U:Filter ι) v z Z →
    Tendsto (fun i => smear ν (v i) p q (z i)) U (𝓝 (gaze ν U v p q Z))

theorem Good.intro (hv : Tendsto v U atTop) (h₀ : ∀ Z ∈ O, Function.Injective Z)
    (h : ∀ Z ∈ O, ∀ z : ι → l → Site, Lift (U:Filter ι) v z Z →
      Integrable (fun X => weighted ν (U:Filter ι) v p q (Sum.elim X Z)) ∧
        Tendsto (fun i => smear ν (v i) p q (z i)) U (𝓝 (gaze ν U v p q Z))) : Good ν U v p q O :=
  ⟨h₀,fun Z hZ => (h Z hZ (fun i j => index (v i) (Z j)) fun _ => grid_limit hv tendsto_const_nhds).1,
    fun Z hZ z hz => (h Z hZ z hz).2⟩

/-- A function with limits along all moving sites is continuous. -/
theorem moving_continuous {Φ : (l → Point 2) → ℝ} {s : ι → (l → Site) → ℝ} (hv : Tendsto v U atTop) (hO : IsOpen O)
    (h : ∀ Z ∈ O, ∀ z : ι → l → Site, Lift (U:Filter ι) v z Z → Tendsto (fun i => s i (z i)) U (𝓝 (Φ Z))) :
    ContinuousOn Φ O := by
  intro Z hZ
  refine ContinuousAt.continuousWithinAt ?_
  by_contra hn
  obtain ⟨ε,hε,hf⟩ : ∃ ε > 0, ∃ᶠ W in 𝓝 Z, ε ≤ dist (Φ W) (Φ Z) := by
    rw [ContinuousAt,Metric.tendsto_nhds] at hn
    push Not at hn
    obtain ⟨ε,hε,hf⟩ := hn
    exact ⟨ε,hε,hf.mono fun W hW => by simpa using hW⟩
  have hW (m : ℕ) : ∃ W ∈ O, dist W Z < 1/((m:ℝ)+1) ∧ ε ≤ dist (Φ W) (Φ Z) := by
    have h₁ : ∀ᶠ W in 𝓝 Z, W ∈ O := eventually_of_mem (hO.mem_nhds hZ) fun _ h => h
    have h₂ : ∀ᶠ W in 𝓝 Z, dist W Z < 1/((m:ℝ)+1) :=
      eventually_of_mem (Metric.ball_mem_nhds Z (by positivity)) fun _ h => h
    obtain ⟨W,h₃,h₄,h₅⟩ := (hf.and_eventually (h₁.and h₂)).exists
    exact ⟨W,h₄,h₅,h₃⟩
  choose W h₁ h₂ h₃ using hW
  -- sites which follow the m-th bad point
  let z (m : ℕ) (i : ι) (j : l) : Site := index (v i) (W m j)
  have hz (m : ℕ) : Lift (U:Filter ι) v (z m) (W m) := fun j => grid_limit hv tendsto_const_nhds
  let P (m : ℕ) (i : ι) : Prop := dist (s i (z m i)) (Φ (W m)) < ε/2 ∧ ∀ j, dist (point (v i) (z m i j)) (W m j) < 1/((m:ℝ)+1)
  have hP (m : ℕ) : ∀ᶠ i in U, P m i := (Metric.tendsto_nhds.mp (h _ (h₁ m) _ (hz m)) (ε/2) (half_pos hε)).and
    (eventually_all.mpr fun j => Metric.tendsto_nhds.mp (hz m j) _ (by positivity))
  classical
  let m (i : ι) : ℕ := Nat.findGreatest (fun m => P m i) (v i)
  have hm (M : ℕ) : ∀ᶠ i in U, P (m i) i ∧ M ≤ m i := by
    filter_upwards [hP M,hv.eventually (eventually_ge_atTop M)] with i h₁ h₂
    exact ⟨Nat.findGreatest_spec (P := fun m => P m i) h₂ h₁,Nat.le_findGreatest h₂ h₁⟩
  have hsmall (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ i in U, 1/((m i:ℝ)+1) < δ := by
    obtain ⟨M,hM⟩ := exists_nat_one_div_lt hδ
    filter_upwards [hm M] with i hi
    refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hM
    exact_mod_cast Nat.succ_le_succ hi.2
  have hlift : Lift (U:Filter ι) v (fun i => z (m i) i) Z := fun j => by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [hm 0,hsmall (δ/2) (half_pos hδ)] with i hi h₄
    have h₅ := hi.1.2 j
    have h₆ := (dist_le_pi_dist (W (m i)) Z j).trans_lt (h₂ (m i))
    linarith only [dist_triangle (point (v i) (z (m i) i j)) (W (m i) j) (Z j),h₄,h₅,h₆]
  obtain ⟨i,hi,hi'⟩ := ((hm 0).and (Metric.tendsto_nhds.mp (h Z hZ _ hlift) (ε/2) (half_pos hε))).exists
  have h₄ := h₃ (m i)
  have h₅ := hi.1.1
  rw [dist_comm] at h₅
  linarith only [dist_triangle (Φ (W (m i))) (s i (z (m i) i)) (Φ Z),h₄,h₅,hi']

theorem Good.continuous (h : Good ν U v p q O) (hv : Tendsto v U atTop) (hO : IsOpen O) :
    ContinuousOn (gaze ν U v p q) O := moving_continuous hv hO h.limit

theorem smear_nonneg (hν : IsFreeBoundaryState betaChi ν) (hp : ∀ k, 0 ≤ p k) (n : ℕ) (z : l → Site) :
    0 ≤ smear ν n p q z :=
  mul_nonneg (by positivity) (tsum_nonneg fun x => mul_nonneg (Finset.prod_nonneg fun k _ => hp k _)
    (kernel_nonneg hν ..))

theorem Good.nonneg (h : Good ν U v p q O) (hj : Joint ν η U v) (hp : ∀ k, 0 ≤ p k) (hZ : Z ∈ O) :
    0 ≤ gaze ν U v p q Z :=
  ge_of_tendsto' (h.limit Z hZ (fun i j => index (v i) (Z j)) fun _ => grid_limit hj.grows tendsto_const_nhds)
    fun _ => smear_nonneg hj.free hp _ _

theorem value_move (h : Joint ν η U v) {k : Type} [Fintype k] (q : k → Label) {X : k → Point 2}
    (hX : Function.Injective X) (a : Point 2) : value ν (U:Filter ι) v q (fun j => X j+a) = value ν (U:Filter ι) v q X := by
  have hX' : Function.Injective fun j => X j+a := fun i j hij => hX (add_right_cancel hij)
  have h₁ := h.moving tendsto_id q hX (z := fun i j => index (v i) (X j)) fun j => grid_limit h.grows tendsto_const_nhds
  have h₂ := h.moving tendsto_id q hX' (z := fun i j => index (v i) a+index (v i) (X j)) fun j => by
    simp only [Function.comp_def,id,point_add,add_comm (point _ (index _ a))]
    exact (grid_limit h.grows tendsto_const_nhds).add (grid_limit h.grows tendsto_const_nhds)
  refine tendsto_nhds_unique h₂ (h₁.congr fun i => ?_)
  simp only [kernel]
  rw [value_shift h.free]

theorem value_turn (h : Joint ν η U v) (hη : 0 < η) (hη' : η < 1/8) {k : Type} [Fintype k] (q : k → Label)
    {X : k → Point 2} (hX : Function.Injective X) {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.transpose*Q = 1) :
    value ν (U:Filter ι) v q (fun j => Q.mulVec (X j)) = value ν (U:Filter ι) v q X := by
  let e := (Fintype.equivFin k).symm
  have he (Y : k → Point 2) : value ν (U:Filter ι) v (q ∘ e) (Y ∘ e) = value ν (U:Filter ι) v q Y := by
    have hs : (fun i => sample ν (q ∘ e) (v i) (Y ∘ e)) = fun i => sample ν q (v i) Y :=
      funext fun i => Harmonic.Limit.reindex e (2^(v i)) ν q (index (v i) ∘ Y)
    rw [value,value,hs]
  have hr := Harmonic.Cluster.rotate h hη hη' (q ∘ e) (X := X ∘ e) (hX.comp e.injective) hQ
  exact (he fun j => Q.mulVec (X j)).symm.trans (hr.trans (he X))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
