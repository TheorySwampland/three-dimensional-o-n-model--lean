module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Flow.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Flow.Origin

/-! # A mixed acceleration on the inner individual row -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Flow

open Posterior

variable {Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}


variable {I : Type} [Fintype I]

/-- The first input after the signals is the common velocity, followed
by an individual velocity and the corresponding mixed acceleration. -/
def rate (S V U A : I → Curve ν) (y : I → ℝ) : Curve ν :=
  Curve.sum fun i =>
    (((Curve.fixed (Window.const ν (y i))).sub (S i)).mul (A i)).sub ((U i).mul (V i))

def rateValue (S V U A : I → Ω → ℝ) (y : I → ℝ) (ω : Ω) : ℝ :=
  ∑ i, ((y i - S i ω) * A i ω - U i ω * V i ω)

theorem rate_val (S V U A : I → Curve ν) (y : I → ℝ) (t : ℝ) :
    (rate S V U A y).val t = rateValue (table S t) (table V t) (table U t) (table A t) y := rfl

theorem drive_rate (S V : I → Curve ν) (y : I → ℝ) (t : ℝ) :
    (drive S V y).vel t = rateValue (table S t) (table V t) (slope S t) (slope V t) y := by
  funext ω
  rw [drive_vel, rateValue, Finset.sum_sub_distrib]
  rfl

variable {S V U A : I → Curve ν} {y : I → ℝ} {L t : ℝ} {D : Ω → ℝ}

theorem rate_bound (h : Majorant ν L D) (hb : Ball ν (table S t) y L)
    (hs : ∀ i, Covered (S i) D t) (hv : ∀ i, Covered (V i) D t)
    (hu : ∀ i, Covered (U i) D t) (ha : ∀ i, Covered (A i) D t)
    (hf : Frozen (rate S V U A y)) :
    CurveBound (rate S V U A y) (fun ω => D ω ^ 3) 1 t := by
  have hz : Small (0 : Ω → ℝ) (fun ω => D ω ^ 3) 1 := by
    intro ω
    rw [Pi.zero_apply, abs_zero, pow_one]
    linarith only [h.floor_cube ω]
  refine ⟨⟨?_, by rw [hf.zero t]; exact hz⟩, by rw [hf.rest t]; exact hz⟩
  rw [rate_val]
  unfold rateValue table
  apply h.sum hb.channels
  intro i ω
  have hp := (sq_nonneg L).trans (h.floor ω)
  have hr : |y i - (S i).val t ω| ≤ 2 * D ω :=
    (abs_sub _ _).trans ((add_le_add ((hb.coordinate i).trans (h.floor ω))
      ((hs i).value ω)).trans_eq (two_mul _).symm)

  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hr ((ha i).value ω) (abs_nonneg _) (by positivity))
    (mul_le_mul ((hu i).value ω) ((hv i).value ω) (abs_nonneg _) hp)).trans
      (by linarith only [sq_nonneg (D ω)])

def Primed (S : I → Curve ν) (L : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, Moderate (S i) L t

theorem Primed.regular (hs : Primed S L)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ball ν (table S t) y L) :
    Regular S y L := by
  intro t ht
  have h := hb t ht
  obtain ⟨D, hd, he⟩ := cover h.large (by linarith only [h.channels, h.large]) (hs t ht)
  exact ⟨_, budget hd h he⟩

theorem Primed.pair (hs : Primed S L) (hv : Primed V L)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ball ν (table S t) y L) :
    Report.Step (average S y (drive S V y).toPath)
      (secondValue (posterior ν (table S 0) y) ((drive S V y).val 0)
        ((scorePath S y).val 0) ((drive S V y).vel 0)) (Real.exp (L ^ 5)) := by
  refine Second.step ?_ (pair_derivative S y (drive S V y))
  intro t ht
  have h := hb t ht
  let P : Fin 2 × I → Curve ν := fun p => ![S,V] p.1 p.2
  have hp (p) : Moderate (P p) L t := by
    obtain ⟨j, i⟩ := p
    fin_cases j
    · exact hs t ht i
    · exact hv t ht i
  have hm : (Fintype.card (Fin 2 × I) : ℝ) ≤ 20 * L := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h.large, h.channels]
  obtain ⟨D, hd, he⟩ := cover h.large hm hp
  have h₁ : ∀ i, Covered (S i) D t := fun i => he (0,i)
  have h₂ : ∀ i, Covered (V i) D t := fun i => he (1,i)
  have hk := budget hd h h₁
  exact (hk.second ((drive_bound hd h h₁ h₂).mono hk.large (by decide))).mono
    (allowance_pow h.large (by decide))

theorem Primed.triple (hs : Primed S L) (hv : Primed V L) (hu : Primed U L) (ha : Primed A L)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ball ν (table S t) y L)
    (h₁ : Frozen (drive S U y)) (h₂ : Frozen (rate S V U A y)) :
    Report.Step (reaction S y (drive S V y) (drive S U y) (rate S V U A y))
      (thirdValue (posterior ν (table S 0) y)
        ((drive S V y).val 0) ((drive S U y).val 0) ((scorePath S y).val 0)
        ((rate S V U A y).val 0) ((drive S V y).vel 0)) (Real.exp (L ^ 5)) := by
  refine Second.step ?_ (triple_derivative S y (drive S V y) h₁ h₂)
  intro t ht
  have h := hb t ht
  let P : Fin 4 × I → Curve ν := fun p => ![S,V,U,A] p.1 p.2
  have hp (p) : Moderate (P p) L t := by
    obtain ⟨j, i⟩ := p
    fin_cases j
    · exact hs t ht i
    · exact hv t ht i
    · exact hu t ht i
    · exact ha t ht i
  have hm : (Fintype.card (Fin 4 × I) : ℝ) ≤ 20 * L := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h.large, h.channels]
  obtain ⟨D, hd, he⟩ := cover h.large hm hp

  have hS : ∀ i, Covered (S i) D t := fun i => he (0,i)
  have hV : ∀ i, Covered (V i) D t := fun i => he (1,i)
  have hU : ∀ i, Covered (U i) D t := fun i => he (2,i)
  have hA : ∀ i, Covered (A i) D t := fun i => he (3,i)
  have hk := budget hd h hS
  exact (hk.reaction (drive_bound hd h hS hV) (drive_bound hd h hS hU)
    (rate_bound hd h hS hV hU hA h₂)).mono (allowance_pow h.large (by decide))

end Flow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
