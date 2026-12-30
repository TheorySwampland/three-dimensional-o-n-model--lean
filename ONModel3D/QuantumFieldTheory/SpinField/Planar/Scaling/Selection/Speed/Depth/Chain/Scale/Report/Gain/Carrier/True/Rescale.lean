module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Group
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The averaged reading of a large cell is a smooth sum of averaged
readings of small cells, up to moments of order one. The weights are
the fourth convolution of the uniform weight on the block. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Layer.Band (Tree.combine Tree.grid)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

/-- Three shifts and one position inside a block of 2n+1 cells. -/
abbrev Quad (n : ℕ) := ↥(box n) × ↥(box n) × ↥(box n) × ↥(box n)

@[expose] def place {n : ℕ} (i : Quad n) : Site := i.1.val + i.2.1.val + i.2.2.1.val + i.2.2.2.val

/-- The smooth sum of the readings of cells of width 2m+1. -/
@[expose] def smooth (n m : ℕ) (σ : Ω) : ℝ := ∑ i : Quad n, (((box n).card:ℝ)^3)⁻¹ *
  reading m (StatisticalMechanics.shift (node (2*m+1) 0 (place i)) σ)

/-- The choices of the large cell, split into cells and positions. -/
private abbrev Split (n m : ℕ) := (Fin 3 → Bool) × (Fin 3 → Bool) × (↥(box n) × ↥(box m)) ×
  (↥(box n) × ↥(box m)) × (↥(box n) × ↥(box m))

private def small {n m : ℕ} (j : Split n m) : Choice m :=
  (j.1,j.2.1,j.2.2.1.2,j.2.2.2.1.2,j.2.2.2.2.2)

private def shifts {n m : ℕ} (j : Split n m) : Site :=
  j.2.2.1.1.val + j.2.2.2.1.1.val + j.2.2.2.2.1.val

private def exchange (n m : ℕ) : Split n m × ↥(box n) ≃ Quad n × Choice m :=
  ⟨fun x => ((x.1.2.2.1.1,x.1.2.2.2.1.1,x.1.2.2.2.2.1,x.2),small x.1),
    fun y => ((y.2.1,y.2.2.1,(y.1.1,y.2.2.2.1),(y.1.2.1,y.2.2.2.2.1),(y.1.2.2.1,y.2.2.2.2.2)),y.1.2.2.2),
    fun _ => rfl,fun _ => rfl⟩

private theorem large_reading (n m : ℕ) (σ : Ω) : reading (Tree.combine n m) σ =
    ∑ j : Split n m, (64 * ((box (Tree.combine n m)).card:ℝ)^3)⁻¹ *
      corner (2*Tree.combine n m+1) j.1 (node (2*m+1) (base (small j)) fun i => shifts j i - n) σ := by
  let G := Tree.grid n m
  have h (j : Split n m) : start (Tree.combine n m) j.2.1 (G j.2.2.1) (G j.2.2.2.1) (G j.2.2.2.2) =
      node (2*m+1) (base (small j)) fun i => shifts j i - n := by
    funext i
    have hv (x : ↥(box n) × ↥(box m)) : (G x).val i = (2*m+1)*x.1.val i + x.2.val i := by
      change (width m • x.1.val + x.2.val) i = _
      simp [width]
    have h₁ := hv j.2.2.1
    have h₂ := hv j.2.2.2.1
    have h₃ := hv j.2.2.2.2
    have hM : ((Tree.combine n m : ℕ):ℤ) = n*(2*m+1)+m := by
      simp only [Tree.combine,width]
      push_cast
      ring
    have hb : base (small j) i = -(m:ℤ) - (if j.2.1 i then 1 else 0) + j.2.2.1.2.val i +
        j.2.2.2.1.2.val i + j.2.2.2.2.2.val i := rfl
    have hs : shifts j i = j.2.2.1.1.val i + j.2.2.2.1.1.val i + j.2.2.2.2.1.val i := rfl
    simp only [start,node]
    rw [h₁,h₂,h₃,hM,hb,hs]
    push_cast
    ring
  rw [reading,mul_sum]
  simp only [Fintype.sum_prod_type (α₁ := Fin 3 → Bool),mul_sum]
  refine sum_congr rfl fun e _ => ?_
  refine sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_prod_type,← G.sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type,← G.sum_comp]
  refine sum_congr rfl fun b _ => ?_
  rw [← G.sum_comp]
  refine sum_congr rfl fun c _ => ?_
  rw [← h (e,g,a,b,c)]

private theorem smooth_split (n m : ℕ) (σ : Ω) : smooth n m σ =
    ∑ j : Split n m, (64 * ((box (Tree.combine n m)).card:ℝ)^3)⁻¹ *
      ∑ d : ↥(box n), corner (2*m+1) j.1 (node (2*m+1) (base (small j)) (shifts j + d.val)) σ := by
  have hc : ((box (Tree.combine n m)).card:ℝ) = (box n).card*(box m).card := by
    have h := Fintype.card_congr (Tree.grid n m)
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at h
    exact_mod_cast h.symm
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun (j : Split n m) (d : ↥(box n)) =>
    (64 * ((box (Tree.combine n m)).card:ℝ)^3)⁻¹ *
      corner (2*m+1) j.1 (node (2*m+1) (base (small j)) (shifts j + d.val)) σ)]
  unfold smooth
  simp only [reading_blend,blend,mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun (q : Quad n) (i : Choice m) => (((box n).card:ℝ)^3)⁻¹ *
    ((64 * ((box m).card:ℝ)^3)⁻¹ * corner (2*m+1) i.1 (base i)
      (StatisticalMechanics.shift (node (2*m+1) 0 (place q)) σ)))]
  symm
  refine Fintype.sum_equiv (exchange n m) _ _ fun x => ?_
  have hw : (((box n).card:ℝ)^3)⁻¹ * (64 * ((box m).card:ℝ)^3)⁻¹ =
      (64 * ((box (Tree.combine n m)).card:ℝ)^3)⁻¹ := by
    rw [hc,← mul_inv]
    congr 1
    ring
  rw [← mul_assoc,corner_shift]
  change _ = (((box n).card:ℝ)^3)⁻¹ * (64 * ((box m).card:ℝ)^3)⁻¹ * _
  rw [hw]
  refine congrArg (_ * ·) (congrArg (corner (2*m+1) x.1.1 · σ) (funext fun i => ?_))
  simp only [node,exchange,place,shifts,Equiv.coe_fn_mk,Pi.add_apply,Pi.zero_apply,small]
  ring

/-- Change of the cell width of the averaged reading. -/
theorem tame_rescale {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ m : ℕ, 1 ≤ m →
      Tame ν.toMeasure C fun σ => reading (Tree.combine n m) σ - smooth n m σ := by
  obtain ⟨C,hC,hx⟩ := tame_block hν (4*n+2)
  refine ⟨C,hC,fun m hm => ?_⟩
  let s := 2*m+1
  let M := Tree.combine n m
  have hM : 2*M+1 = (2*n+1)*s := by
    simp only [M,s,Tree.combine,width]
    ring
  have hM' : ((2*M+1 : ℕ):ℤ) = (2*n+1)*s := by exact_mod_cast hM
  let c := (64 * ((box M).card:ℝ)^3)⁻¹
  let a (j : Split n m) : Site := fun i => shifts j i - n
  let b (j : Split n m) : Site := fun i => shifts j i + n
  have hsum (j : Split n m) (f : Site → ℝ) : ∑ u ∈ cells (a j) (b j), f u =
      ∑ d : ↥(box n), f (shifts j + d.val) := by
    rw [sum_coe_sort (box n) fun d => f (shifts j + d)]
    refine sum_nbij' (fun u => u - shifts j) (fun d => shifts j + d) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      refine (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun i => ?_
      have := mem_cells.mp hu i
      simp only [a,b] at this
      rw [Pi.sub_apply]
      omega
    · intro d hd
      refine mem_cells.mpr fun i => ?_
      have := (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mp hd i
      simp only [a,b,Pi.add_apply]
      omega
    · exact fun u _ => add_sub_cancel _ _
    · exact fun d _ => add_sub_cancel_left _ _
    · exact fun u _ => congrArg f (add_sub_cancel _ _).symm
  have ht (j : Split n m) : Tame ν.toMeasure C fun σ =>
      corner (2*M+1) j.1 (node s (base (small j)) (a j)) σ -
        ∑ d : ↥(box n), corner s j.1 (node s (base (small j)) (shifts j + d.val)) σ := by
    let l := node s (base (small j)) (a j)
    have hr : (fun i => l i + (2*M+1 : ℕ)) = node s (base (small j)) fun i => b j i + 1 := by
      funext i
      simp only [l,node,a,b]
      rw [hM']
      ring
    have h₁ := hx j.1 s ((4*n+2)*s) (base (small j)) (a j) (b j) (reach (2*M+1) j.1 l) (by omega)
      le_rfl (fun i => by simp only [a,b]; omega) fun i => by
        have h₂ := congrFun hr i
        have h₃ : (0:ℤ) ≤ n*s := by positivity
        have h₄ : (0:ℤ) ≤ s := Int.natCast_nonneg s
        change l i ≤ _ ∧ _
        rw [← h₂,hM']
        refine ⟨by linarith only [h₃,h₄],?_⟩
        change if j.1 i then l i + (2*n+1)*(s:ℤ) + s ≤ reach (2*M+1) j.1 l i ∧
          reach (2*M+1) j.1 l i - l i ≤ _ else reach (2*M+1) j.1 l i + s ≤ l i ∧
            l i + (2*n+1)*(s:ℤ) - reach (2*M+1) j.1 l i ≤ _
        simp only [reach,hM']
        push_cast
        split_ifs <;> constructor <;> linarith only [h₃,h₄]
    have h₂ := h₁.mul (-1)
    simp only [abs_neg,abs_one,one_mul] at h₂
    convert h₂ using 2 with σ
    rw [hsum j fun u => corner s j.1 (node s (base (small j)) u) σ,corner_wedge,hr]
    ring
  have hw : ∑ _j : Split n m, |c| ≤ 1 := by
    have h₁ := blend_weight M
    have hcard : Fintype.card (Split n m) = Fintype.card (Choice M) := by
      have h := Fintype.card_congr (Tree.grid n m)
      simp only [Fintype.card_prod] at h ⊢
      rw [h]
    rw [sum_const,card_univ] at h₁ ⊢
    rw [hcard]
    exact h₁.le
  have hs := Tame.sum univ hC hw fun j _ => ht j
  simp only [one_mul,mul_sub,sum_sub_distrib] at hs
  convert hs using 2 with σ
  rw [large_reading,smooth_split]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
