module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin.Size

/-! For each fixed enlargement choose the number of labels before the lattice scale. The exit cost and collision estimate then hold for every residual graph with the prescribed intact region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin

open Filter MeasureTheory Threshold Bridge
open Bridge.Prediction (observedSites mem_observedSites region mem_region)
open Bridge.Chain (flat mag probe damage family)
open Bridge.Chain.Projection (shortage)
open Relative (points duration duration_pos)
open Relative.Probe (frame frame_span lifted_points frame_outside frame_inside points_in points_total)
open Critical (Spacing)
open StatisticalMechanics.PhaseDiagram (spinTwoPoint)
open StatisticalMechanics.PhaseDiagram.XY (freeState freeLaw)
open scoped Topology ENNReal Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2} {Λ : Finset Site}
    {q : ↥Λ → ℝ} {D Y : Finset ↥Λ} {a b : ↥Λ} {o z x y : Site}
    {i j d k n L R : ℕ} {ρ c C γ : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ

open Bridge.Prediction (Shrink)
open Critical (slidingConstant slidingConstant_pos pointDecayConstant pointDecayConstant_pos)
open Height.Local (outerRecord Intact)
variable {B m : ℕ}
local notation "D₀" => observedSites Λ (frame o i)

def stay (Λ : Finset Site) (o : Site) (i m : ℕ) (u : List ↥Λ) :=
  ∀ x ∈ u, x.val-o ∈ box (m*2^i)

def Quiet (ν : ProbabilityMeasure (SpinConfiguration 2)) (i m n : ℕ)
    (o : Site) (Λ : Finset Site) :=
  ∀ q : ↥Λ → ℝ, Intact q o (m*2^i) →
    Chain.Protected (freeGraph betaChi_pos.le Λ) q (observedSites Λ (frame o i)) (stay Λ o i m) (12*axial ν (m*2^i)) n

theorem faces (hν : IsFreeBoundaryState betaChi ν) (o : Site) (i : ℕ) (hm : 32 ≤ m) :
    ∀ᶠ Λ : Finset Site in atTop, ∀ a ∈ observedSites Λ (frame o i),
      ∀ b ∈ observedSites Λ (frame o i),
      ENNReal.ofReal (response (freeGraph betaChi_pos.le Λ) 1 a b) ≤
        Chain.kept (freeGraph betaChi_pos.le Λ) (stay Λ o i m) a b +
          ENNReal.ofReal (12*axial ν (m*2^i)) := by
  have hr : 2*(16*2^i) ≤ m*2^i := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hm
  have hh (x) (hx : x ∈ frame o i) : x-o ∈ box (16*2^i) :=
    mem_region.mp (frame_outside o i hx)
  filter_upwards [(eventually_all_finset (frame o i)).mpr fun x hx =>
    (eventually_all_finset (frame o i)).mpr fun y hy =>
      Prediction.six_faces hν (hh x hx) (hh y hy) hr] with Ω h a ha b hb
  have he := h _ ((mem_observedSites ..).mp ha) _ ((mem_observedSites ..).mp hb) a b rfl rfl
  refine he.trans (add_le_add (le_of_eq (tsum_congr fun w => ?_)) le_rfl)
  by_cases hp : stay Ω o i m w
  · exact (ite_eq_left hp).trans (ite_eq_left hp).symm
  exact (ite_eq_right hp).trans (ite_eq_right hp).symm

theorem one_pristine (h : Relative.Pristine ν q D) (hq : q ≤ 1) :
    Relative.Pristine ν 1 D :=
  ⟨fun _ _ => rfl,fun a ha b hb => (h.lower a ha b hb).trans (response_mono G hq ..)⟩

theorem quiet_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν)
    (hq : Long.Profile.Quiet ν P) (hB : Shrink ν B) :
    ∃ b : ℕ, ∀ d > b, B*16 ≤ 2^d ∧
      ∀ᶠ i : ℕ in atTop, P i → outerRecord ν i → ∀ o : Site,
        ∀ᶠ Λ : Finset Site in atTop, Quiet ν i (2^d) (2^(d-b)) o Λ := by
  obtain ⟨a,ha,hlo⟩ := lower hν
  obtain ⟨b,hb,hba⟩ := (((tendsto_pow_atTop_atTop_of_one_lt
    (by decide : (1:ℕ)<2)).eventually_ge_atTop (B*16)).and
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_ge_atTop
        (4*escape/a))).exists
  refine ⟨b,fun d hd => ?_⟩
  have hu := hb.trans (Nat.pow_le_pow_right (by decide) hd.le)
  have hh : 32 ≤ (2:ℕ)^d := by have := hB.1; omega
  let n : ℕ := 2^(d-b)
  have hn : 2 ≤ n := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1 ≤ d-b)
  have ht : (n:ℝ) * (2:ℝ)^b = (↑(2^d:ℕ):ℝ) := by
    unfold n
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_two,← pow_add,Nat.sub_add_cancel hd.le]
  have he : 4*(n:ℝ)*(escape/(↑(2^d:ℕ):ℝ)) ≤ a := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),← ht]
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mp hba)
      (Nat.cast_nonneg (α := ℝ) n)]
  have ε : 0 < a^2 / (n:ℝ)^2 := by unfold n; positivity
  refine ⟨hu,?_⟩
  filter_upwards [hlo,tiny_on hν hq 0 ε] with v hlo' hg hv hr o
  filter_upwards [faces hν o v hh,hg hv o] with Ω hf ht'
  intro q hq
  obtain ⟨hΩ,hp⟩ := hq.frame hB hν hu
  have hD := lifted_points hΩ
  have h₀ := bulk_pos hν v
  have hl := hlo' hr hD (one_pristine hp hq.upper)
  refine ⟨hq.nonneg,hq.upper,hp.clean,fun w hw j hj => hq.clean j
    (mem_region.mpr (hw j hj)),mul_nonneg (by norm_num) (axial_nonneg hν _),hf,hn,
    (mul_pos ha h₀).trans_le hl,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (ht' _ hD) (by positivity)).trans
      (le_trans ?_ (pow_le_pow_left₀ (mul_pos ha h₀).le hl 2))
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    change (n:ℝ)^2 * _ ≤ _
    field_simp
    exact le_rfl
  refine (mul_le_mul_of_nonneg_left (price hν hD (by positivity : 0 < (2:ℕ)^d))
    (by positivity : (0:ℝ) ≤ 4*n)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right he h₀.le).trans hl

theorem quiet (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hB : Shrink ν B) :
    ∃ b : ℕ, ∀ d > b, B*16 ≤ 2^d ∧
      ∀ᶠ i : ℕ in atTop, outerRecord ν i → ∀ o : Site,
        ∀ᶠ Λ : Finset Site in atTop, Quiet ν i (2^d) (2^(d-b)) o Λ := by
  obtain ⟨b,hb⟩ := quiet_on hν (Long.Profile.Quiet.of_vanishing hν hF hW (fun _ => True)) hB
  exact ⟨b, fun d hd => ⟨(hb d hd).1, (hb d hd).2.mono fun _ h => h trivial⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin
end
