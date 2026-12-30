module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Drop
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Support
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One stair: a finer letter, a coarser letter drawn from it, and a
final letter drawn from both. The exchange of the letter of the first
cell becomes a vector of the final letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Function MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open Recovery.Layer.Band (domain)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region)
open Meet.Reading (Hilbert)
open UniqueCFT.Report (Law)
open Spin (joint)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

section
variable {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C] {L n N : ℕ}
    {P : Sensor F 0 L} {Q : Sensor C 0 L} {κ : ℝ} {U : Finset Site}

private theorem card_floor {A : Type} [Fintype A] {P : Sensor A 0 L} (hP : Floor P κ) (σ : Ω) :
    κ*Fintype.card A ≤ 1 := by
  calc
    κ*Fintype.card A = ∑ _ : A, κ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ a, (P.read σ 0).mass a := sum_le_sum fun a _ => hP σ 0 a
    _ = 1 := (P.read σ 0).total

theorem swap_bound (hκ : 0 < κ) (hκ' : κ ≤ 1) (hP : Floor P κ) (hQ : Floor Q κ) (hU : U ⊆ box N)
    (h₀ : (0:Site) ∈ U) (z : Site → F × C) (σ : Ω) : |swapAt P Q U 0 z σ| ≤ 2*|Real.log κ| := by
  have h₁ : (1:ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos
  have h₂ : (1:ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have h₃ := card_floor hP σ
  have h₄ := card_floor hQ σ
  have hlog {x : ℝ} (h : κ^2 ≤ x ∧ x ≤ 1) : -(2*|Real.log κ|) ≤ Real.log x ∧ Real.log x ≤ 0 := by
    have e₁ := Real.log_le_log (by positivity) h.1
    rw [Real.log_pow] at e₁
    rw [abs_of_nonpos (Real.log_nonpos hκ.le hκ')]
    exact ⟨by push_cast at e₁; linarith only [e₁],Real.log_nonpos ((by positivity : (0:ℝ) ≤ κ^2).trans h.1) h.2⟩
  have hf := quot_test hκ hP hQ (z 0)
  have hi := hf.integrable (resample (mix P Q (earlier 0)) ((box N).restrict z) U σ).toMeasure
  have e₁ := hlog (x := ∫ τ, quot P Q κ (z 0) τ ∂(resample (mix P Q (earlier 0)) ((box N).restrict z) U σ).toMeasure)
    ⟨by simpa using integral_mono (integrable_const (κ^2)) hi fun τ => (quot_bounds hκ hP hQ (z 0) τ).1,
      by simpa using integral_mono hi (integrable_const (1:ℝ)) fun τ => (quot_bounds hκ hP hQ (z 0) τ).2⟩
  have e₂ := hlog (x := κ*(Fintype.card C:ℝ)/Fintype.card F)
    ⟨by
      rw [le_div_iff₀ (by positivity)]
      calc
        κ^2*(Fintype.card F:ℝ) = κ*(κ*Fintype.card F) := by ring
        _ ≤ κ*1 := mul_le_mul_of_nonneg_left h₃ hκ.le
        _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hκ.le,
      by
        rw [div_le_one (by positivity)]
        exact h₄.trans h₂⟩
  rw [swap_mean hκ hU h₀]
  exact abs_le.mpr ⟨by linarith only [e₁.2,e₂.1],by linarith only [e₁.1,e₂.2]⟩

theorem centered_swap (hκ : 0 < κ) (hκ' : κ ≤ 1) (hP : Floor P κ) (hQ : Floor Q κ) (hU : U ⊆ box n)
    (v : Site) : Centered L (n+1) (swapAt P Q U v) := by
  have h₁ : (1:ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos
  have h₂ : (1:ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hc : (0:ℝ) < (Fintype.card F:ℝ)*Fintype.card C := by positivity
  have hb (S : Set Site) : ∃ M, ∀ (x : Site → F × C) (σ : Ω), |load (mix P Q S) x U σ| ≤ M :=
    load_bounded (by positivity) (mix_floor hκ hP hQ S)
      ((mul_le_mul hκ' (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le h₂ h₁))
        (inv_nonneg.mpr hc.le) zero_le_one).trans_eq (mul_one 1)) U
  obtain ⟨M,hM⟩ := hb (earlier v)
  obtain ⟨M',hM'⟩ := hb (insert v (earlier v))
  have hs {z : Site} (hz : Block.index 0 L z ∈ around U) : z ∈ (region 0 L (box (n+1)) : Set Site) := by
    obtain ⟨u,hu,hz⟩ := hz
    refine mem_coe.mpr (Block.mem_region.mpr ((box_mem_iff _ _).mpr fun j => ?_))
    have h₃ := (box_mem_iff _ _).mp (hU hu) j
    have h₄ := hz j
    push_cast
    exact ⟨by omega,by omega⟩
  refine ⟨⟨fun {w w'} hw => funext fun σ => ?_,fun w => (measurable_load ..).sub (measurable_load ..),M+M',
    fun w σ => (abs_sub _ _).trans (add_le_add (hM w σ) (hM' w σ))⟩,fun w σ τ h => ?_⟩
  · have hx (i : Site) (hi : i ∈ U) : w i = w' i := hw i (Critical.Cut.box_subset (Nat.le_succ n) (hU hi))
    rw [swapAt,swapAt,load_letters _ hx,load_letters _ hx]
  · rw [swapAt,swapAt,load_depends _ w U fun z hz => h z (hs hz),load_depends _ w U fun z hz => h z (hs hz)]

end

/-- The data of one stair. -/
structure Stair {F C B : Type} [Fintype F] [Fintype C] [Fintype B] [Nonempty F] [Nonempty C]
    [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace B] [MeasurableSingletonClass B] {L : ℕ} (ν : ProbabilityMeasure Ω) (p : Letters B) (P : Sensor F 0 L)
    (K : F → Law C) (O : Sensor B 0 L) (J : F × C → B → ℝ) (κ δ : ℝ) : Prop where
  report : Reported ν p O κ δ
  under : Under (duo P K) O J
  repeated : Repeated L P.read
  fine : Floor P κ
  rough : Floor (coarse P K) κ
  small : ∀ n ≥ 4, (mix P (coarse P K) (earlier 0)).Small n (domain n) δ

/-- A box which contains the set. -/
def room (U : Finset Site) : ℕ := Classical.choose (eventually_subset_box U).exists

theorem room_sub (U : Finset Site) : U ⊆ box (room U) := Classical.choose_spec (eventually_subset_box U).exists

theorem drop_sub {Z B : Type} [Fintype Z] [Fintype B] [Nonempty Z] {L : ℕ} (D : Sensor Z 0 L) (O : Sensor B 0 L)
    (J : Z → B → ℝ) (n : ℕ) (H G : (Site → Z) → Ω → ℝ) : drop D O J n (fun z σ => H z σ - G z σ) =
      fun w σ => drop D O J n H w σ - drop D O J n G w σ := by
  funext w σ
  simp only [drop,mul_sub,sum_sub_distrib]

variable {F C B : Type} [Fintype F] [Fintype C] [Fintype B] [Nonempty F] [Nonempty C]
    [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace B] [MeasurableSingletonClass B] {L : ℕ} {ν : ProbabilityMeasure Ω} {p : Letters B}
    {P : Sensor F 0 L} {K : F → Law C} {O : Sensor B 0 L} {J : F × C → B → ℝ} {κ δ : ℝ}

/-- The vector of the exchange at the origin inside a set. -/
def exch (s : Stair ν p P K O J κ δ) (U : Finset Site) : Hilbert p :=
  if (0:Site) ∈ U then s.report.vector (drop (duo P K) O J (room U+1) (swapAt P (coarse P K) U 0)) else 0

theorem exch_eq (s : Stair ν p P K O J κ δ) {U : Finset Site} (h₀ : (0:Site) ∈ U) {n N : ℕ} (hU : U ⊆ box n)
    (hN : n+1 ≤ N) : exch s U = s.report.vector (drop (duo P K) O J N (swapAt P (coarse P K) U 0)) := by
  have h (m : ℕ) (hm : U ⊆ box m) := centered_swap s.report.positive s.report.one s.fine s.rough hm 0
  rw [exch,ite_eq_left h₀,← drop_box s.under (le_max_left (room U+1) N) (h _ (room_sub U)).toLocal,
    ← drop_box s.under (le_max_right (room U+1) N) ((h n hU).toLocal.mono hN)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
