module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Criterion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Countable
import Mathlib.Data.Finsupp.Encodable

/-! A finite combination is tested on one actual mesh, with a common
temperature and spacing for every nonzero coefficient. Different
linear inequalities may use different return sequences. Rounding with two positive radial
corrections lets all these combinations have integer coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Finsupp (linearCombination)
open Crossing (Sector)
open Length (Band)
open scoped Topology

theorem tests_countable : Countable (Sector × (Node →₀ ℤ) × ℕ) := by
  let := countable_nodes
  let f : Sector → Fin 3 := fun g => match g with
    | .singlet => 0
    | .odd => 1
    | .charged => 2
  let : Finite Sector := Finite.of_injective f (by
    unfold f
    intro i j
    cases i <;> cases j <;> decide)
  infer_instance

def reading (g : Sector) (i : Node) (β : ℝ) (A : Spacing) : ℝ :=
  raw g (pointAt i) β A - (if g = .singlet then 1 else 0)

def check (g : Sector) (c : Node →₀ ℝ) (k : ℕ) (β : ℝ) (A : Spacing) : Prop :=
  -(1 / (k + 1 : ℝ)) ≤ linearCombination ℝ (fun i => reading g i β A) c

def Inequalities (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (hu : ∀ i, 0 < u i)
    (P Y : FieldLaw 2) (e : ℝ) : Prop :=
  ∀ (g : Sector) (c : Node →₀ ℤ), 0 ≤ linearCombination ℤ (mode (g := g) (e := e)) c →
    ∀ k : ℕ, RowTest T q u hu P (profile P) Y (check g (expand c) k)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {T : ℕ → ℝ} {q η c C e Δ : ℝ} {u : ℕ → ℕ} {Q P Y : FieldLaw 2}
  {b : ℕ → Band} {a z : ℕ → Spacing}

theorem linear_limit (h : Realization S b a z P) (hS : IsRawField S)
    (hs : Scales P Δ) (g : Sector) (c : Node →₀ ℝ) :
    Tendsto (fun j => linearCombination ℝ (fun i => reading g i (b j) (a j)) c) atTop
      (𝓝 (linearCombination ℝ (residual P Δ g) c)) := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,reading,residual]
  exact tendsto_finsetSum _ fun i _ => ((raw_limit h hS hs g
    (node_interior i)).sub_const (if g = .singlet then 1 else 0)).const_mul (c i)

theorem inequalities_iff (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos (profile P)) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c)
    (hY : Y ∈ Infrared.cluster P (profile P)) (hs : Scales Y Δ) :
    Inequalities T q u h.pos P Y e ↔ PositiveAt Y Δ e := by
  constructor
  · intro he g
    apply integer_iff.mpr
    intro d hd
    rw [← expand_apply]
    have h₀ : Tendsto (fun k : ℕ => 1 / (k+1:ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ht := h₀.neg
    rw [neg_zero] at ht
    refine le_of_tendsto' ht fun k => ?_
    obtain ⟨_,_,_,hr,hf⟩ := (he g d hd k).realization hS h hT hq hz hl ho hg hc
    exact le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
      (linear_limit hr hS hs g (expand d)) hf
  · intro he g d hd k
    have hh := integer_iff.mp (he g) d hd
    rw [← expand_apply] at hh
    obtain ⟨t,ht,hy⟩ := ho.realize hY
    have hv (b : ℕ → Band) (a z : ℕ → Spacing) (hr : Realization S b a z Y) :
        ∀ᶠ j in atTop, check g (expand d) k (b j) (a j) := by
      have hk : -(1 / (k+1:ℝ)) < 0 := neg_neg_of_pos (by positivity)
      exact ((linear_limit hr hS hs g (expand d)).eventually_const_lt (hk.trans_le hh)).mono
        fun _ hu => hu.le
    have hw := ho.eventual_rows hS h hT hq hz hl hg hc (Y := Y) (A := check g (expand d) k)
      hv (s := Real.exp ∘ t) (fun _ => Real.exp_pos _) (Real.tendsto_exp_atTop.comp ht) hy.1
    exact ⟨Real.exp ∘ t,fun _ => Real.exp_pos _,Real.tendsto_exp_atTop.comp ht,hy.1,
      (hw.mono fun _ h' => h'.frequently).frequently⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral
end
