module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relative.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relative.Matched
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relative.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relative.Speed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fisher.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Reread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Run all arriving labels at the same relative precision, in every
row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.Relative

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Bridge
open Scaling.Equator.Window.Bridge.Relative

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Ramp Ramp.Budget.Trial Ramp.Shell.Fisher
open UniqueCFT.Entropy (cmi)
open Magnetic (old labels Sample Tag)

variable {Ω : Type} [MeasurableSpace Ω] {B : ℝ}

variable {ν : Ramp.Channel.State} {X : ℝ} {U J P : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag}

theorem panel_flow (hν : ResamplesWindow β U ν) (hj : J ⊆ U) (hp : P ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (Y : Panel) (hy : Y.support ⊆ U) (he : Disjoint D Y.read.toRight)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i,
      (∫ p, Ramp.Shell.Fisher.more β ν X U J (P \ J) D A (Budget.Plan.Fisher.input X Y) 0 1 p t i ∂Magnetic.law ν X A) ≤ B) :
    cmi (Magnetic.localH ν X U) (Magnetic.old (truth P)) (Magnetic.labels (White.labels J D) A) (Magnetic.old Y.read) ≤
      Y.support.card * B := by
  let Q := P \ J
  let μ := Magnetic.law ν X A
  let F := fun t p i => Ramp.Shell.Fisher.more β ν X U J Q D A (Budget.Plan.Fisher.input X Y) 0 1 p t i
  let g : ℝ → Magnetic.Sample → ℝ := fun t p => ∑ i, F t p i
  have hq : Q ⊆ U := sdiff_subset.trans hp
  have hl (i) : DependsOn (Budget.Plan.Fisher.input X Y i) (U : Set Site) := by
    intro σ τ h
    simp only [Budget.Plan.Fisher.input,Ramp.Channel.signal,h _ (hy i.1.property)]
  have hm : Measurable (Function.uncurry g) := measurable_fun_sum _ fun i _ =>
    Ramp.Shell.Fisher.measurable_more ν X J hq D A (Budget.Plan.Fisher.continuous_input X Y) 0 1 i
  have hn (t) (p) : 0 ≤ g t p := sum_nonneg fun _ _ => Ramp.Shell.Fisher.more_nonneg ..
  have hf (t) (i) (_ : i ∈ univ) : Integrable (fun p => F t p i) μ :=
    (Ramp.Shell.Fisher.more_integral X hν hj hq hd ha (Budget.Plan.Fisher.continuous_input X Y) hl 0 1 t i).1
  have hi (t) : Integrable (g t) μ := integrable_finsetSum _ (hf t)
  have hg (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : (∫ p, g t p ∂μ) ≤ Y.support.card*2*B := by
    unfold g
    rw [integral_finsetSum _ (hf t)]
    refine (sum_le_sum (s := univ) fun i _ => hb t ht i).trans_eq ?_
    simp [sum_const,nsmul_eq_mul]
  have h := integrated μ g hm hn hi hg
  let E := fun p => increment (Ramp.Budget.Trial.Magnetic.state β ν X U J D A p)
    (Ramp.Budget.Trial.Magnetic.angleLaw β ν X U J D A p Q) (Ramp.Budget.Trial.Magnetic.refined β ν X U J D A p Q)
      (Budget.Plan.Fisher.input X Y) 0 1
  have hE (p) : (∫ t in (0:ℝ)..1, g t p) = 2 * E p := by
    have e := Ramp.Shell.Fisher.identity (Ramp.Budget.Trial.Magnetic.state β ν X U J D A p)
      (Ramp.Budget.Trial.Magnetic.angleLaw β ν X U J D A p Q) (Ramp.Budget.Trial.Magnetic.refined β ν X U J D A p Q)
      (Ramp.Budget.Trial.Magnetic.refined_measurable ..) (Budget.Plan.Fisher.continuous_input X Y) le_rfl
      (show (0 : (↥Y.support × Fin 2) → ℝ) ≤ 1 from fun _ => zero_le_one)
      (Ramp.Budget.Trial.Magnetic.mixture ν X D A p hq).symm
    simpa only [Pi.one_apply,one_mul,g,F,E,Ramp.Shell.Fisher.more] using e
  simp_rw [hE] at h
  rw [integral_const_mul] at h
  rw [(Ramp.Budget.Plan.Fisher.cmi_increment X Y hν hj hp hd ha hy he).2]
  change (∫ p, E p ∂μ) ≤ _
  linarith only [h]

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (boxSum)
open NonGaussian.Threshold (boxSum_pos)
open Ramp Ramp.Budget.Trial
open Ramp.Budget.Plan.Fisher (panel_tags site_mem)

variable {ν : Ramp.Channel.State} {ε E C γ K : ℝ} {n k : ℕ}

theorem of_pointwise (hν : Row β ν)
    (hk : (k:ℝ) ≤ ε*n) (hK : 0 < K) (hm : Pointwise β ν (n+1) K) :
    Bound β ν ε k (4*(1+K)) := by
  intro R Λ U P J D A X Z N J₀ σ Y μ hmass hμ hu hj hp hd ha hx hz hn hJ ht hy hv he hc hs hw hq
  let B := 4*(1+K) * (NonGaussian.boxSum ν R / ((R:ℝ)+1)^3) * (N^ε * J₀ + 1/N^k)
  have hr := (hμ U (Subset.refl _)).window
  have h₁ : Disjoint D Y.read.toRight :=
    disjoint_left.mpr fun j hj' hy' => he j hj' (Budget.Plan.Fisher.site_mem hy')
  refine le_trans (panel_flow (X := X) hr hj hp hd ha Y hy.1 h₁
    (B := Z/X * B) ?_) ?_
  · intro v h i
    refine rate Y hr hj hp hd ha hx hy he h.1 i ?_
    let W : Panel := ⟨Y.support,fun x => v * Y.weight x⟩
    have hW : W.Fits U Z := by
      refine ⟨hy.1,fun x h' => ?_⟩
      have h₀ := hy.2 x h'
      exact ⟨mul_nonneg h.1 h₀.1,(mul_le_of_le_one_left h₀.1 h.2).trans h₀.2⟩
    have hh : Limited (D ∪ W.read.toRight) (Z+Z) := by
      rw [Budget.Plan.Fisher.panel_tags]
      exact hv.union (tags_limited hz hW)
    have hd' (j) (hj' : j ∈ D ∪ W.read.toRight) : j.1 ∈ U :=
      (mem_union.mp hj').elim (hd j) fun hy' => hW.1 (Budget.Plan.Fisher.site_mem hy')
    exact one_point hν hk hK hm σ i.1.val i.2 hmass hμ hu hj hp hd' ha hx hn hJ ht hh
      (hc _ i.1.property) (hs _ i.1.property) (hw _ i.1.property) (hq v h _ i.1.property)
  exact le_of_eq (by unfold B; ring)

/-- Both the moment order and the price are common to all thermal rows. -/
theorem finite (a : Bridge.Calibrated E C γ) (hε : 0 < ε) (k : ℕ) :
    ∃ F : ℝ, 0 < F ∧ ∀ (β : ℝ) (ν : Ramp.Channel.State), Row β ν → Bound β ν ε k F := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((k:ℝ)/ε)
  have hk := (div_le_iff₀' hε).mp hn.le
  obtain ⟨K,hK,h⟩ := High.bound a 1 (Nat.succ_pos n)
  let L := (2:ℝ)^(2*(n+1)) * K
  have hL : 0 < L := by unfold L; positivity
  refine ⟨4*(1+L),by positivity,?_⟩
  intro β ν hν
  have : Coupling β := ⟨hν.pos,hν.le⟩
  intro R Λ U P J D A X Z N J₀ σ Y
  exact of_pointwise hν hk hL (pointwise (Nat.succ_pos n) (h β ν hν)) σ Y

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.Relative
end
