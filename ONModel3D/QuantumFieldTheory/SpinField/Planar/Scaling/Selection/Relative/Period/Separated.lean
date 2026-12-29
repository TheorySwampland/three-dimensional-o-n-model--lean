module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Cotangent.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Separated.Quotient
import Mathlib.Tactic.NormNum

/-! Common observation, frame and Gram entries on the arc quotient
give the period test through their evaluations on stationary jets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Separated

open Filter Terminal Measured MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open scoped Topology

variable {ι α : Type} [Fintype ι] {n M : ℕ} {F : ι → MvPowerSeries ι ℝ}
    {T : Observation ι α} {G : Table ι ℝ} {hz : ∀ i, constantCoeff (F i) = 0}

private theorem pair_generator (B : Table ι (Jet ℂ n)) (y : α → Jet ℂ n) (u v : Column ι n) :
    Axis.pair B u (generator T y v) =
      ∑ i, ∑ j, u i * v j * (∑ k, B i k * y (T.shift (T.row k) j)) := by
  change (∑ i, ∑ k, u i * (generator T y v) k * B i k) = _
  simp only [generator, columns_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem compare_of_reciprocity {B : Table ι (Jet ℂ n)} {y : α → Jet ℂ n}
    (h : ∀ i j, (∑ k, B i k * y (T.shift (T.row k) j)) =
      ∑ k, B j k * y (T.shift (T.row k) i)) (K : ι → Column ι n) :
    Compare (generator T y) K (fun _ => B) := by
  have hs (u v : Column ι n) : Axis.pair B u (generator T y v) =
      Axis.pair B v (generator T y u) := by
    rw [pair_generator, pair_generator, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [h i j, mul_comm (u i) (v j)]
  intro i j L
  simpa only [hs (K i) (K j), sub_self, map_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))

variable [DecidableEq ι]

structure Record (T : Observation ι α) (F : ι → MvPowerSeries ι ℝ)
    (hz : ∀ i, constantCoeff (F i) = 0) (G : Table ι ℝ) (M : ℕ) where
  value : α → Quotient F M
  mark : Table ι (Quotient F M)
  gram : Table ι (Quotient F M)
  seed : ∀ z, (residue hz (value z) : ℂ) = T.seed z
  normal : ∀ i j, residue hz (mark i j) = if i = j then 1 else 0
  ordinary : ∀ i j, residue hz (gram i j) = G i j
  swap : ∀ i j, gram i j = gram j i
  sense : ∀ n (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n),
    let y := fun z => (evaluate hn ψ (value z)).val
    let K := Period.project (evaluate hn ψ) mark
    let B := Period.project (evaluate hn ψ) gram
    let v := fun i => euler n (position ψ i)
    (∀ z, euler n (y z) = ∑ i, y (T.shift z i) * v i) ∧
    (∀ j, ∑ i, Axis.derivative ψ j i • K i = generator T y (K j)) ∧
    columns K v = v ∧
    (∀ i j, (∑ k, B i k * y (T.shift (T.row k) j)) =
      ∑ k, B j k * y (T.shift (T.row k) i))

def Record.test (r : Record T F hz G M) : Test F T hz G M := by
  let lift (x : Quotient F M) := (project_surjective F M x).choose
  have hlift (x : Quotient F M) : project F M (lift x) = x :=
    (project_surjective F M x).choose_spec
  let q := fun z => lift (r.value z)
  let K := fun i j => lift (r.mark i j)
  let B (i j : ι) := (1/2 : ℝ) • (lift (r.gram i j) + lift (r.gram j i))
  have hb (i j : ι) : project F M (B i j) = r.gram i j := by
    change project F M ((1/2 : ℝ) • (lift (r.gram i j) + lift (r.gram j i))) = r.gram i j
    rw [map_smul, map_add, hlift, hlift, r.swap j i, ← two_smul ℝ, smul_smul]
    norm_num
  refine ⟨Cotangent.pair q, K, fun _ => B, fun _ i j => ?_, fun i j => ?_, ?_⟩
  · exact congrArg ((1/2 : ℝ) • ·) (add_comm _ _)
  · have he : QuotientRing.residue F M hz (B i j) = G i j := by
      rw [← residue_project, hb, r.ordinary]
    simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => G i j) atTop (𝓝 (G i j)))
  · intro n hn ψ
    let y := fun z => (evaluate hn ψ (r.value z)).val
    let K' := Period.project (evaluate hn ψ) r.mark
    let B' := Period.project (evaluate hn ψ) r.gram
    have hy : readPair ψ ∘ Cotangent.pair q = y := by
      funext z
      rw [Function.comp_apply, Cotangent.pair_apply]
      change (ψ (lift (r.value z))).val = (evaluate hn ψ (r.value z)).val
      rw [← hlift (r.value z), evaluate_project, hlift]
    have hK : Period.project ψ K = K' := by
      funext i j
      change (ψ (lift (r.mark i j))).val = (evaluate hn ψ (r.mark i j)).val
      rw [← hlift (r.mark i j), evaluate_project, hlift]
    have hB : Period.project ψ B = B' := by
      funext i j
      change (ψ (B i j)).val = (evaluate hn ψ (r.gram i j)).val
      rw [← hb i j, evaluate_project]
    obtain ⟨he, hp, hv, hs⟩ := r.sense n hn ψ
    change Equation T (position ψ) (readPair ψ ∘ Cotangent.pair q) ∧
      Frame ψ (generator T (readPair ψ ∘ Cotangent.pair q)) (Period.project ψ K) ∧
      Compare (generator T (readPair ψ ∘ Cotangent.pair q)) (Period.project ψ K)
        (fun _ => Period.project ψ B)
    rw [hy, hK, hB]
    refine ⟨fun z => ⟨?_, he z⟩, ⟨fun i j => ?_, hp, hv⟩, compare_of_reciprocity hs K'⟩
    · change Jet.constant ℂ n (evaluate hn ψ (r.value z)).val = T.seed z
      rw [← hlift (r.value z), evaluate_project, constant_project hz, ← residue_project, hlift]
      exact r.seed z
    · change Jet.constant ℂ n (evaluate hn ψ (r.mark i j)).val = _
      rw [← hlift (r.mark i j), evaluate_project, constant_project hz, ← residue_project, hlift,
        r.normal]
      split <;> simp

theorem jets (h : ∀ M, Nonempty (Record T F hz G M)) :
    Linear.JetReading (fun i => UniqueCFT.Rigidity.Arc.complexSeries ι (F i)) T :=
  (Period.discrete (fun M => (h M).map Record.test)).reading.jets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Separated
end
