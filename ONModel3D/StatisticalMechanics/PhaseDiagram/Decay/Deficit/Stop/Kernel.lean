module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Bridge
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Deduct

/-! The pair tables of a walk and their losses as positive kernels, positive/companion.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset MeasureTheory

namespace Schatten

variable {Ω X : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The means of products under a density form a positive kernel. -/
theorem kernel_mean {w : Ω → ℝ} (hw : Integrable w μ) (h0 : ∀ ω, 0 ≤ w ω) {z : ℝ} (hz : 0 ≤ z)
    {W : X → Ω → ℝ} (hW : ∀ x, Ladder.Walk.Tame μ (W x)) :
    Kernel fun x y => (∫ ω, w ω * (W x ω * W y ω) ∂μ) / z := by
  refine ⟨fun x y => ?_,fun n _ p t => ?_⟩
  · simp only [mul_comm (W x _)]
  · have hi (a b : n) : Integrable (fun ω => w ω * (W (p a) ω * W (p b) ω)) μ :=
      ((hW (p a)).mul (hW (p b))).integrable hw
    have h₁ : ∑ a, ∑ b, t a * t b * ((∫ ω, w ω * (W (p a) ω * W (p b) ω) ∂μ) / z) =
        (∫ ω, w ω * (∑ a, t a * W (p a) ω) ^ 2 ∂μ) / z := by
      have h₂ : (fun ω => w ω * (∑ a, t a * W (p a) ω) ^ 2) =
          fun ω => ∑ a, ∑ b, t a * t b * (w ω * (W (p a) ω * W (p b) ω)) := funext fun ω => by
        rw [sq,sum_mul_sum,mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun b _ => by ring
      rw [h₂,integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hi a b).const_mul _,
        sum_div]
      refine sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => (hi a b).const_mul _,sum_div]
      exact sum_congr rfl fun b _ => by rw [integral_const_mul,mul_div_assoc]
    rw [h₁]
    exact div_nonneg (integral_nonneg fun ω => mul_nonneg (h0 ω) (sq_nonneg _)) hz

/-- A positive kernel on a finite family. -/
theorem Kernel.posSemidef {D : X → X → ℝ} (hD : Kernel D) {n : Type} [Fintype n] (p : n → X) :
    (Matrix.of fun a b => D (p a) (p b)).PosSemidef := by
  refine posSemidef_iff.mpr ⟨?_,fun z => ?_⟩
  · ext a b
    simp only [Matrix.of_apply,Matrix.conjTranspose_apply,star_trivial]
    exact hD.1 _ _
  · refine (hD.2 n p z).trans (le_of_eq ?_)
    simp only [dotProduct,Matrix.mulVec,Matrix.of_apply,mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- The second moments grow with the density. -/
theorem moment_below {n : Type} [Fintype n] {w w' : Ω → ℝ} (hw : Integrable w μ)
    (hw' : Integrable w' μ) (h : ∀ ω, w ω ≤ w' ω) {W : n → Ω → ℝ}
    (hW : ∀ x, Ladder.Walk.Tame μ (W x)) : Below (Matrix.of fun x y => ∫ ω, w ω * (W x ω * W y ω) ∂μ)
      (Matrix.of fun x y => ∫ ω, w' ω * (W x ω * W y ω) ∂μ) := by
  have h₁ := (kernel_mean (hw'.sub hw) (fun ω => sub_nonneg.mpr (h ω)) zero_le_one hW).posSemidef
    (fun x : n => x)
  have h₂ : (Matrix.of fun x y => ∫ ω, w' ω * (W x ω * W y ω) ∂μ) -
      (Matrix.of fun x y => ∫ ω, w ω * (W x ω * W y ω) ∂μ) =
        Matrix.of fun x y => (∫ ω, (w' - w) ω * (W x ω * W y ω) ∂μ) / 1 := by
    ext x y
    have hi := (hW x).mul (hW y)
    rw [Matrix.sub_apply,Matrix.of_apply,Matrix.of_apply,Matrix.of_apply,div_one,
      ← integral_sub (hi.integrable hw') (hi.integrable hw)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply]
    ring
  rw [Below,h₂]
  exact h₁

end Schatten

namespace Ladder.Walk

open Report

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)

/-- A table of any order. -/
abbrev Entry (V : Type) : Type := Σ r : ℕ, Fin r → V

/-- A table corrected to the third order with the posterior means after `k` reports. -/
def reading (Q : V → Ω → ℝ) (k : ℕ) (ξ : Record K) (a : Entry V) : Ω → ℝ :=
  Tensor.third (T.mean k ξ) Q a.2

theorem tame_sum {ι : Type} (s : Finset ι) {F : ι → Ω → ℝ} (h : ∀ i ∈ s, Tame μ (F i)) :
    Tame μ fun ω => ∑ i ∈ s, F i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Tame.const 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem tame_third {Q : V → Ω → ℝ} (hQ : ∀ a, Tame μ (Q a)) (E : (Ω → ℝ) → ℝ) {r : ℕ}
    (x : Fin r → V) : Tame μ (Tensor.third E Q x) := by
  change Tame μ fun ω => ∑ S : Finset (Fin r), (∏ i ∈ S, Q (x i) ω) * Tensor.removal
    (fun B => if #B ≤ 3 then Tensor.cumulant E (fun i => Q (x i)) B else 0) Sᶜ
  exact tame_sum _ fun S _ => (Tame.prod S fun i => hQ (x i)).mul (Tame.const _)

theorem tame_reading {Q : V → Ω → ℝ} (hQ : ∀ a, Tame μ (Q a)) (k : ℕ) (ξ : Record K) (a : Entry V) :
    Tame μ (T.reading Q k ξ a) := tame_third hQ _ _

/-- The pair table after `k` reports. -/
def pairTable (Q : V → Ω → ℝ) (k : ℕ) (ξ : Record K) (a b : Entry V) : ℝ :=
  T.wide k ξ fun ω => T.reading Q k ξ a ω * T.reading Q k ξ b ω

/-- The loss of the pair table at a step. -/
def lossTable (Q : V → Ω → ℝ) (k : Fin K) (ξ : Record K) (a b : Entry V) : ℝ :=
  T.lost k ξ fun ω => T.reading Q (k.val+1) ξ a ω * T.reading Q (k.val+1) ξ b ω

theorem kernel_pair {Q : V → Ω → ℝ} (hQ : ∀ a, Tame μ (Q a)) (k : ℕ) (ξ : Record K) :
    Schatten.Kernel (T.pairTable Q k ξ) :=
  Schatten.kernel_mean (T.shadow_integrable k ξ) (T.shadow_nonneg k ξ) (T.mass_nonneg k ξ)
    (T.tame_reading hQ k ξ)

theorem kernel_loss {Q : V → Ω → ℝ} (hQ : ∀ a, Tame μ (Q a)) (k : Fin K) (ξ : Record K) :
    Schatten.Kernel (T.lossTable Q k ξ) := by
  refine Schatten.kernel_mean ?_ (fun ω => sub_nonneg.mpr (T.shadow_succ k ξ ω)) (T.mass_nonneg _ ξ)
    (T.tame_reading hQ (k.val+1) ξ)
  exact (((Tame.const 1).add ((Tame.const _).mul (T.tame_raw k ξ))).integrable
    (T.shadow_integrable k.val ξ)).sub (T.shadow_integrable (k.val+1) ξ)

theorem known_mean (k : ℕ) {ξ ξ' : Record K} (h : Same k ξ ξ') : T.mean k ξ = T.mean k ξ' := by
  have h₁ : T.density k ξ = T.density k ξ' := funext fun ω => T.density_known k ω ξ ξ' h
  funext F
  simp only [mean,mass,h₁]

theorem known_wide (k : ℕ) {ξ ξ' : Record K} (h : Same k ξ ξ') : T.wide k ξ = T.wide k ξ' := by
  have h₁ : T.density k ξ = T.density k ξ' := funext fun ω => T.density_known k ω ξ ξ' h
  have h₂ : T.shadow k ξ = T.shadow k ξ' := funext fun ω => T.shadow_known k ω ξ ξ' h
  funext F
  simp only [wide,mass,h₁,h₂]

theorem known_pair (Q : V → Ω → ℝ) (k : ℕ) : Known k (T.pairTable Q k) := fun ξ ξ' h => by
  funext a b
  simp only [pairTable,reading,T.known_mean k h,T.known_wide k h]

theorem known_loss (Q : V → Ω → ℝ) (k : Fin K) : Known (k.val+1) (T.lossTable Q k) := fun ξ ξ' h => by
  have h₁ : T.density (k.val+1) ξ = T.density (k.val+1) ξ' :=
    funext fun ω => T.density_known (k.val+1) ω ξ ξ' h
  have h₂ : T.shadow (k.val+1) ξ = T.shadow (k.val+1) ξ' :=
    funext fun ω => T.shadow_known (k.val+1) ω ξ ξ' h
  have h₃ : T.shadow k.val ξ = T.shadow k.val ξ' :=
    funext fun ω => T.shadow_known k.val ω ξ ξ' (h.mono (Nat.le_succ _))
  have h₄ : T.raw k ξ = T.raw k ξ' := funext fun ω => T.raw_known k ω ξ ξ' (h.mono (Nat.le_succ _))
  have h₅ : ξ k = ξ' k := h k (Nat.lt_succ_self _)
  funext a b
  simp only [lossTable,lost,reading,mass,T.known_mean (k.val+1) h,h₁,h₂,h₃,h₄,h₅]

end Ladder.Walk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
