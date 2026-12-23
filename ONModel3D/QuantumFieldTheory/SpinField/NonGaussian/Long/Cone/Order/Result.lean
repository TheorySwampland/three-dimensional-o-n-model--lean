module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.State
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Green

/-! The readings at arrival states. From the local inputs and the inputs of the active vertex all joint readings of clocks follow the potential after one measure of the first mark, the readings between local windows have the values of the potential, and the terminal vertex has a limiting law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter QFTInfra.Foundation
open Bridge Bridge.Chain
open Threshold
open Height.Wave (Space)
open State (Window Arrival place potential)
open Relative.Probe (frame)
open Bridge.Prediction (mem_observedSites)
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : ℕ → ℕ} {S : ℕ → Arrival}
  {𝒰 : Ultrafilter ℕ} {g : Point 2 → ℝ} {C₀ α ρ : ℝ} {f : Space → ℝ}

/-- The arrival states along a sequence of scales as media. -/
@[reducible] def media (hν : IsFreeBoundaryState betaChi ν) (v : ℕ → ℕ) (S : ℕ → Arrival)
    (hq : ∀ i, 0 ≤ (S i).q) (i : ℕ) : Medium := medium hν (v i) (S i) (hq i)

/-- The start weights at the active vertices. -/
def source (hν : IsFreeBoundaryState betaChi ν) (v : ℕ → ℕ) (S : ℕ → Arrival)
    (hq : ∀ i, 0 ≤ (S i).q) (i : ℕ) : (media hν v S hq i).I → ℝ≥0∞ :=
  fun x => ENNReal.ofReal (active (v i) (S i) x)

theorem exists_base (hρ : 0 < ρ) : ∃ κ, Base κ ρ := by
  have hw := cut_window hρ
  refine ⟨cut 0 ρ,hw,hw.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (Window.compact hw) hw.nonneg (x := 0) ?_⟩
  rw [cut_one hρ (by rw [norm_zero])]
  exact one_ne_zero

private theorem real_limit {a : ℕ → ℝ} {L : ℝ} (ha : ∀ i, 0 ≤ a i) (hL : 0 ≤ L)
    (h : Tendsto (fun i => ENNReal.ofReal (a i)) 𝒰 (𝓝 (ENNReal.ofReal L))) :
    Tendsto a 𝒰 (𝓝 L) := by
  have ht := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
  rw [ENNReal.toReal_ofReal hL] at ht
  exact ht.congr fun i => ENNReal.toReal_ofReal (ha i)

theorem list_limit (R : List (List (Space → ℝ))) {F : List (Space → ℝ) → ℕ → ℝ≥0∞}
    {L : List (Space → ℝ) → ℝ} (hL : ∀ m ∈ R, 0 ≤ L m)
    (h : ∀ m ∈ R, Tendsto (F m) 𝒰 (𝓝 (ENNReal.ofReal (L m)))) :
    0 ≤ (R.map L).sum ∧ Tendsto (fun i => (R.map fun m => F m i).sum) 𝒰
      (𝓝 (ENNReal.ofReal (R.map L).sum)) := by
  induction R with
  | nil => simp
  | cons m R ih =>
    obtain ⟨h₀,h₁⟩ := ih (fun n hn => hL n (List.mem_cons_of_mem _ hn))
      fun n hn => h n (List.mem_cons_of_mem _ hn)
    have hm := hL m List.mem_cons_self
    simp only [List.map_cons,List.sum_cons]
    refine ⟨add_nonneg hm h₀,?_⟩
    rw [ENNReal.ofReal_add hm h₀]
    exact (h m List.mem_cons_self).add h₁

theorem clean_potential (g : Point 2 → ℝ) (α : ℝ) (x : Space) (hx : x ≠ 0) :
    α * clean g x = potential α g x := by rw [clean_eq hx]; rfl

/-- All joint readings from the active vertex follow the potential after the first mark. -/
theorem carried (hν : IsFreeBoundaryState betaChi ν) (hq : ∀ i, 0 ≤ (S i).q)
    (hr : ∀ i, 0 < (S i).row (v i)) (hG : Regular (clean g)) (hα : 0 < α) (hρ : 8 < ρ)
    (H : Local 𝒰 (media hν v S hq) (clean g) C₀ α 8 ρ)
    (hσ : Start 𝒰 (media hν v S hq) ρ (source hν v S hq)) :
    ∃ k : Measure Space, Flow.Carried ν v 𝒰 S (potential α g) k := by
  obtain ⟨κ,hκ⟩ := exists_base (ρ := (8+ρ)/2) (by linarith only [hρ])
  obtain ⟨k,hk,hc⟩ := hσ.carried H hG hα hκ (by linarith only [hρ]) (by linarith only [hρ])
  refine ⟨k,hk,fun l f hne hl hf => ?_⟩
  have hn {m : List (Space → ℝ)} (hm : Windows m 8) (hm' : m ≠ []) :
      0 ≤ Flow.ordered (potential α g) k m f := by
    obtain ⟨φ,t,rfl⟩ := List.exists_cons_of_ne_nil hm'
    rw [← ordered_congr (clean_potential g α)]
    refine integral_nonneg fun x => mul_nonneg ((hm φ List.mem_cons_self).nonneg x) ?_
    rw [tail_wave]
    exact mul_nonneg (by positivity) (hG.pot_nonneg (hG.wave_window
      (fun ψ hψ => hm ψ (List.mem_cons_of_mem _ hψ)) hf).nonneg x)
  have hperm (m) (hm : m ∈ l.permutations) : Windows m 8 ∧ m ≠ [] := by
    have hp := List.mem_permutations.mp hm
    refine ⟨Windows.perm hl hp,fun h => hne ?_⟩
    rw [h] at hp
    exact (List.nil_perm.mp hp)
  obtain ⟨h₀,h₁⟩ := list_limit (𝒰 := 𝒰) l.permutations
    (F := fun m i => (media hν v S hq i).read (source hν v S hq i) m f)
    (L := fun m => Flow.ordered (potential α g) k m f)
    (fun m hm => hn (hperm m hm).1 (hperm m hm).2) fun m hm => by
      obtain ⟨φ,t,rfl⟩ := List.exists_cons_of_ne_nil (hperm m hm).2
      have hw := (hperm _ hm).1
      rw [← ordered_congr (clean_potential g α)]
      exact hc φ t f (hw φ List.mem_cons_self) (fun ψ hψ => hw ψ (List.mem_cons_of_mem _ hψ)) hf
  have hln : ∀ φ ∈ l, ∀ x, 0 ≤ φ x := fun φ hφ => (hl φ hφ).nonneg
  have he (i : ℕ) : ENNReal.ofReal (Flow.reading (S i) ν (v i) l f) = (l.permutations.map fun m =>
      (media hν v S hq i).read (source hν v S hq i) m f).sum := by
    rw [reading_joint hν (hq i)]
    exact (media hν v S hq i).joint_orders (active_nonneg (hr i)) (fun _ => hf.nonneg _) hln
  refine real_limit (fun i => ?_) h₀ (by simpa only [he] using h₁)
  rw [reading_joint hν (hq i)]
  exact (media hν v S hq i).joint_nonneg (active_nonneg (hr i)) (fun _ => hf.nonneg _) hln

/-- All joint readings between two local windows in the radii of the arrival states. -/
theorem between_limit (hν : IsFreeBoundaryState betaChi ν) (hq : ∀ i, 0 ≤ (S i).q)
    (hG : Regular (clean g)) (hα : 0 < α) (hρ : 8 < ρ)
    (H : Local 𝒰 (media hν v S hq) (clean g) C₀ α 8 ρ) (L : List (Space → ℝ)) (a b : Space → ℝ)
    (hL : Windows L 8) (ha : Window a 8) (hb : Window b 8) :
    Tendsto (fun i => Full.between (S i) ν (v i) L a b / (((2:ℝ)^(v i))^6 * axial ν (2^(v i)))) 𝒰
      (𝓝 (Full.joined (potential α g) α L a b)) := by
  obtain ⟨κ,hκ⟩ := exists_base (ρ := ρ) (by linarith only [hρ])
  have hI (m) (hm : Windows m 8) : 0 ≤ ∫ x, a x * pot (clean g) (wave (clean g) m b) x :=
    integral_nonneg fun x => mul_nonneg (ha.nonneg x) (hG.pot_nonneg (hG.wave_window hm hb).nonneg x)
  have hval (m : List (Space → ℝ)) : α⁻¹ * ∫ x, a x * Flow.tail (potential α g) m b x =
      α^m.length * ∫ x, a x * pot (clean g) (wave (clean g) m b) x := by
    rw [← tail_congr (clean_potential g α)]
    simp only [tail_wave]
    rw [← integral_const_mul,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    field_simp
    ring
  obtain ⟨h₀,h₁⟩ := list_limit (𝒰 := 𝒰) L.permutations
    (F := fun m i => (media hν v S hq i).read ((media hν v S hq i).spot a) m b)
    (L := fun m => α⁻¹ * ∫ x, a x * Flow.tail (potential α g) m b x)
    (fun m hm => by
      rw [hval]
      exact mul_nonneg (by positivity) (hI m (Windows.perm hL (List.mem_permutations.mp hm))))
    fun m hm => by
      rw [hval]
      exact H.limit hG hα.le hκ (Window.mono ha hρ.le)
        (Windows.perm hL (List.mem_permutations.mp hm)) hb hρ
  have hs (i : ℕ) (x : ↥(S i).box) : 0 ≤ a (place (v i) (S i).o x.val) /
      ((((2:ℝ)^(v i))^3)^2 * axial ν (2^(v i))) :=
    div_nonneg (ha.nonneg _) (mul_nonneg (by positivity) (medium hν (v i) (S i) (hq i)).unit_pos.le)
  have hLn : ∀ φ ∈ L, ∀ x, 0 ≤ φ x := fun φ hφ => (hL φ hφ).nonneg
  have he (i : ℕ) : ENNReal.ofReal (Full.between (S i) ν (v i) L a b /
      (((2:ℝ)^(v i))^6 * axial ν (2^(v i)))) = (L.permutations.map fun m =>
        (media hν v S hq i).read ((media hν v S hq i).spot a) m b).sum := by
    rw [between_joint hν (hq i)]
    exact (media hν v S hq i).joint_orders (hs i) (fun _ => hb.nonneg _) hLn
  have hj : Full.joined (potential α g) α L a b =
      (L.permutations.map fun m => α⁻¹ * ∫ x, a x * Flow.tail (potential α g) m b x).sum := by
    rw [Full.joined,List.sum_map_mul_left]
  rw [hj]
  refine real_limit (fun i => ?_) h₀ (by simpa only [he] using h₁)
  rw [between_joint hν (hq i)]
  exact (media hν v S hq i).joint_nonneg (hs i) (fun _ => hb.nonneg _) hLn

/-- The two mark formula near the centre of the arrival states. -/
theorem inner_formula (hν : IsFreeBoundaryState betaChi ν) (hq : ∀ i, 0 ≤ (S i).q)
    (hG : Regular (clean g)) (hα : 0 < α) (hρ : 8 < ρ)
    (H : Local 𝒰 (media hν v S hq) (clean g) C₀ α 8 ρ) :
    Full.Inner ν v 𝒰 S (potential α g) α :=
  fun L a b _ _ hL ha hb => between_limit hν hq hG hα hρ H L a b hL ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
