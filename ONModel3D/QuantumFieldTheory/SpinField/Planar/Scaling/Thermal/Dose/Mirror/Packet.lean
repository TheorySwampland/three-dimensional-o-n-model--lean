module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Cluster

/-! Select a single critical cluster law from moving null probes. The
power of the prediction envelope uses the thermal exponent of precisely
that law. No global choice of a magnetic limit is made. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror

open Critical Scalar Filter MeasureTheory NonGaussian Stress.Fixed
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {f : RealTest} {s : Set ℝ} {C U L d α e δ : ℝ} {k : ℕ}
  {n r u : ℕ → ℕ} {X : ℕ → Observable}

structure Packet (ν : ProbabilityMeasure (SpinConfiguration 2)) (d : ℝ)
    (n r : ℕ → ℕ) (X : ℕ → Observable) : Prop where
  strict : StrictMono n
  start : ∀ i, 2 ≤ r i
  positive : ∀ i, 0 < n i
  test : ∀ i, Test ν (r i) (X i)
  small : ∀ k : ℕ, ∀ᶠ i in atTop, k * r i ≤ n i
  growth : ∃ A > (0:ℝ), ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ᶠ i in atTop,
    prediction (X i) ⌊v * n i⌋₊ ≤ A * v^(-d)

theorem scaled_support (h : ∀ k : ℕ, ∀ᶠ i in atTop, k*r i ≤ n i)
    {v : ℝ} (hv : 0 < v) : ∀ᶠ i in atTop, r i ≤ ⌊v * n i⌋₊ := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1/v)
  filter_upwards [h j] with i hi
  refine Nat.le_floor ?_
  have he := mul_le_mul_of_nonneg_right ((div_lt_iff₀' hv).mp hj).le
    (Nat.cast_nonneg (α := ℝ) (r i))
  rw [one_mul,mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hv.le)

theorem Packet.reindex (h : Packet ν d n r X) (hu : StrictMono u) :
    Packet ν d (n ∘ u) (r ∘ u) (X ∘ u) := by
  obtain ⟨A,hA,hg⟩ := h.growth
  exact ⟨h.strict.comp hu,fun _ => h.start _,fun _ => h.positive _,fun _ => h.test _,
    fun _ => hu.tendsto_atTop.eventually (h.small _), A,hA,
    fun v hv hv' => hu.tendsto_atTop.eventually (hg v hv hv')⟩

theorem packet (h : ∀ i, Witness ν α δ (i+1) (r i) (n i) (X i))
    (hn : StrictMono n) (hs : Unit.Scale ν n e) :
    Packet ν (e+α) n r X := by
  have hr (i) : 0 < r i := by have := (h i).start; omega
  have hp (i) : 0 < n i := (Nat.mul_pos (Nat.succ_pos i) (hr i)).trans_le (h i).large
  have hsmall (k : ℕ) : ∀ᶠ i in atTop, k*r i ≤ n i := by
    filter_upwards [eventually_ge_atTop k] with i hi
    exact (Nat.mul_le_mul_right _ (hi.trans (Nat.le_succ _))).trans (h i).large
  refine ⟨hn,fun i => (h i).start,hp,fun i => (h i).test,hsmall,2,by norm_num,?_⟩
  intro v hv hv'
  let l := fun i => ⌊v * (n i:ℝ)⌋₊
  have h₁ : Tendsto (fun i => Scalar.weight α (l i) (n i)) atTop (𝓝 (v^α)) :=
    ((tendsto_nat_floor_mul_div_atTop hv.le).comp
      (tendsto_natCast_atTop_atTop.comp hn.tendsto_atTop)).rpow_const (Or.inl hv.ne')
  have h₂ := (hs v hv).div h₁ (by positivity)
  have h₃ : v^(-e) / v^α < 2 * v^(-(e+α)) := by
    rw [← Real.rpow_sub hv,show -e-α = -(e+α) by ring]
    linarith only [Real.rpow_pos_of_pos hv (-(e+α))]
  filter_upwards [scaled_support hsmall hv,h₂.eventually_le_const h₃] with i hi hhi
  have hl : 0 < l i := (hr i).trans_le hi
  have hl' : l i ≤ n i := by
    exact_mod_cast (Nat.floor_le (show 0 ≤ v * (n i:ℝ) by positivity)).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hv')
  have hw : 0 < Scalar.weight α (l i) (n i) :=
    Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr hl) (Nat.cast_pos.mpr (hp i))) _
  exact ((le_div_iff₀' hw).mpr ((h i).upper _ hi hl')).trans hhi

theorem thin (h : ∀ i, Witness ν α δ (i+1) (r i) (n i) (X i)) (hu : StrictMono u) :
    ∀ i, Witness ν α δ (i+1) ((r ∘ u) i) ((n ∘ u) i) ((X ∘ u) i) := by
  intro i
  have h' := h (u i)
  exact { h' with large :=
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hu.id_le i))).trans h'.large }

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror
end
