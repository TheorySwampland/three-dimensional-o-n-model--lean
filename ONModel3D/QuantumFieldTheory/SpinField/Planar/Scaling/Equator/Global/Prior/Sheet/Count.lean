module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Thin
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Count the sites near a Lipschitz graph in its own frame. A cell of
side one half in the frame contains at most one site. Over each cell of
the base plane the heights fill an interval of the order of the distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open Finset StatisticalMechanics
open scoped Matrix

namespace Graph

variable {b : ℝ} (g : Graph b) {x y c : Site} {r l : ℕ} {V : Finset Site}

theorem coordinate_sub (x y : Site) (i : Fin 3) :
    g.coordinate (x-y) i = g.coordinate x i - g.coordinate y i := by
  simp only [coordinate,Pi.sub_apply,Int.cast_sub,mul_sub,sum_sub_distrib]

theorem entry_le (i j : Fin 3) : |g.frame i j| ≤ 1 := by
  have h := congrFun (congrFun g.orthogonal i) i
  rw [Matrix.mul_apply,Matrix.one_apply_eq] at h
  simp only [Matrix.transpose_apply] at h
  have hs := single_le_sum (f := fun j => g.frame i j * g.frame i j)
    (fun j _ => mul_self_nonneg _) (mem_univ j)
  exact abs_le_one_iff_mul_self_le_one.mpr (hs.trans_eq h)

theorem coordinate_dist (x y : Site) (i : Fin 3) :
    |g.coordinate x i - g.coordinate y i| ≤ 3 * dist x y := by
  rw [← coordinate_sub,coordinate]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => dist x y) fun j _ => ?_).trans_eq
    (by simp))
  rw [abs_mul]
  have h := dist_le_pi_dist x y j
  rw [Int.dist_eq] at h
  have h' : |((x-y) j : ℝ)| ≤ dist x y := by simpa using h
  exact (mul_le_of_le_one_left (abs_nonneg _) (g.entry_le i j)).trans h'

theorem isometric (x : Site) : ∑ i, g.coordinate x i ^ 2 = ∑ j, (x j : ℝ)^2 := by
  let v : Fin 3 → ℝ := fun j => x j
  have h : g.frameᵀ * g.frame = 1 := mul_eq_one_comm.mp g.orthogonal
  have he : (g.frame *ᵥ v) ⬝ᵥ (g.frame *ᵥ v) = v ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
  simp only [sq]
  exact he

/-- Cell of side one half in the frame, height first. -/
def cell (x : Site) : ℤ × ℤ × ℤ :=
  (⌊2 * g.coordinate x 0⌋,⌊2 * g.coordinate x 1⌋,⌊2 * g.coordinate x 2⌋)

theorem cell_injective : Function.Injective g.cell := by
  intro x y h
  have hc (i : Fin 3) (he : ⌊2 * g.coordinate x i⌋ = ⌊2 * g.coordinate y i⌋) :
      g.coordinate (x-y) i ^ 2 ≤ 1/4 := by
    have ha := Int.abs_sub_lt_one_of_floor_eq_floor he
    rw [coordinate_sub]
    have hb : |g.coordinate x i - g.coordinate y i| ≤ 1/2 := by
      rw [← mul_sub,abs_mul,abs_two] at ha
      linarith
    calc
      _ = |g.coordinate x i - g.coordinate y i|^2 := (sq_abs _).symm
      _ ≤ (1/2)^2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = _ := by norm_num
  have h₀ := hc 0 (congrArg Prod.fst h)
  have h₁ := hc 1 (congrArg (fun z => z.2.1) h)
  have h₂ := hc 2 (congrArg (fun z => z.2.2) h)
  have hs := g.isometric (x-y)
  rw [Fin.sum_univ_three] at hs
  have hz : ∑ j, (x-y) j ^ 2 < 1 := by
    have : ((∑ j, (x-y) j ^ 2 : ℤ) : ℝ) < 1 := by
      push_cast
      rw [← hs]
      linarith
    exact_mod_cast this
  funext j
  have hj := single_le_sum (f := fun j => (x-y) j ^ 2) (fun j _ => sq_nonneg _) (mem_univ j)
  have h0 : (x-y) j ^ 2 = 0 := le_antisymm (by omega) (sq_nonneg _)
  have h0' : (x-y) j = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h0
  rw [Pi.sub_apply] at h0'
  omega

/-- A site at distance at most l from a site near the graph. -/
theorem height_near (hl : 1 ≤ l) (hy : g.Near b y) (hd : dist x y ≤ l) :
    |g.coordinate x 0 - g.height (g.coordinate x 1) (g.coordinate x 2)| ≤ 10 * (|b|+1) * l := by
  have h (i : Fin 3) : |g.coordinate x i - g.coordinate y i| ≤ 3 * l :=
    (g.coordinate_dist x y i).trans (by linarith)
  have hb := le_abs_self b
  have hz := abs_nonneg b
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hh := g.lipschitz (g.coordinate y 1) (g.coordinate y 2) (g.coordinate x 1) (g.coordinate x 2)
  have hh' : b * (|g.coordinate y 1 - g.coordinate x 1| + |g.coordinate y 2 - g.coordinate x 2|) ≤
      |b| * (6*l) := by
    rw [abs_sub_comm (g.coordinate y 1),abs_sub_comm (g.coordinate y 2)]
    exact mul_le_mul hb (by linarith [h 1,h 2]) (by positivity) hz
  have ht : g.coordinate x 0 - g.height (g.coordinate x 1) (g.coordinate x 2) =
      (g.coordinate x 0 - g.coordinate y 0) +
      ((g.coordinate y 0 - g.height (g.coordinate y 1) (g.coordinate y 2)) +
       (g.height (g.coordinate y 1) (g.coordinate y 2) -
        g.height (g.coordinate x 1) (g.coordinate x 2))) := by ring
  rw [ht]
  refine (abs_add_le _ _).trans ((add_le_add (h 0) ((abs_add_le _ _).trans
    (add_le_add hy (hh.trans hh')))).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hl' hz]

private def base (g : Graph b) (c : Site) (r : ℕ) (i : Fin 3) : Finset ℤ :=
  Icc (⌊2 * g.coordinate c i⌋ - (12*r+1)) (⌊2 * g.coordinate c i⌋ + (12*r+1))

private theorem mem_base (hx : dist x c ≤ 2*r) (i : Fin 3) :
    ⌊2 * g.coordinate x i⌋ ∈ base g c r i := by
  have h := abs_le.mp (g.coordinate_dist x c i)
  have h₁ := Int.floor_le (2 * g.coordinate c i)
  have h₂ := Int.lt_floor_add_one (2 * g.coordinate c i)
  have h₃ := Int.floor_le (2 * g.coordinate x i)
  have h₄ := Int.lt_floor_add_one (2 * g.coordinate x i)
  refine mem_Icc.mpr ⟨?_,?_⟩
  · have : ((⌊2 * g.coordinate c i⌋ - (12*r+1) : ℤ) : ℝ) < (⌊2 * g.coordinate x i⌋ + 1 : ℤ) := by
      push_cast
      linarith [h.1]
    exact Int.lt_add_one_iff.mp (by exact_mod_cast this)
  have : ((⌊2 * g.coordinate x i⌋ : ℤ) : ℝ) < (⌊2 * g.coordinate c i⌋ + (12*r+1) + 1 : ℤ) := by
    push_cast
    linarith [h.2]
  exact Int.lt_add_one_iff.mp (by exact_mod_cast this)

private def column (g : Graph b) (l : ℕ) (a : ℤ × ℤ) : Finset ℤ :=
  Icc ⌊2 * g.height (a.1/2) (a.2/2) - 22*(|b|+1)*l⌋ ⌊2 * g.height (a.1/2) (a.2/2) + 22*(|b|+1)*l⌋

private theorem mem_column (hl : 1 ≤ l) (hy : g.Near b y) (hd : dist x y ≤ l) :
    ⌊2 * g.coordinate x 0⌋ ∈ column g l (⌊2 * g.coordinate x 1⌋,⌊2 * g.coordinate x 2⌋) := by
  have h := g.height_near hl hy hd
  have hb := le_abs_self b
  have hz := abs_nonneg b
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hc (u : ℝ) : |u - (⌊2*u⌋:ℝ)/2| ≤ 1/2 := by
    have h₁ := Int.floor_le (2*u)
    have h₂ := Int.lt_floor_add_one (2*u)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hh := (g.lipschitz (g.coordinate x 1) (g.coordinate x 2)
    ((⌊2*g.coordinate x 1⌋:ℝ)/2) ((⌊2*g.coordinate x 2⌋:ℝ)/2)).trans
    (mul_le_mul hb (add_le_add (hc _) (hc _)) (by positivity) hz)
  have h₁ := abs_le.mp h
  have h₂ := abs_le.mp hh
  have h₃ : |b| ≤ (|b|+1)*l := by nlinarith [mul_le_mul_of_nonneg_left hl' hz]
  exact mem_Icc.mpr ⟨Int.floor_le_floor (by dsimp only; linarith [h₁.1,h₂.1]),
    Int.floor_le_floor (by dsimp only; linarith [h₁.2,h₂.2])⟩

private theorem column_card (hl : 1 ≤ l) (a : ℤ × ℤ) :
    ((column g l a).card : ℝ) ≤ 46*(|b|+1)*l := by
  have hz := abs_nonneg b
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hm : 1 ≤ (|b|+1)*l := by nlinarith [mul_le_mul_of_nonneg_left hl' hz]
  let H := 2 * g.height (a.1/2) (a.2/2)
  let M := 22*(|b|+1)*l
  have h₁ := Int.floor_le (H+M)
  have h₂ := Int.lt_floor_add_one (H-M)
  have hle : ⌊H-M⌋ ≤ ⌊H+M⌋ + 1 := by
    have := Int.floor_le_floor (show H-M ≤ H+M by unfold M; linarith)
    omega
  have hc : ((column g l a).card : ℝ) = (⌊H+M⌋ + 1 - ⌊H-M⌋ : ℤ) := by
    have : ((column g l a).card : ℤ) = ⌊H+M⌋ + 1 - ⌊H-M⌋ := by
      change ((Icc ⌊H-M⌋ ⌊H+M⌋).card : ℤ) = _
      rw [Int.card_Icc,Int.toNat_of_nonneg (by omega)]
    exact_mod_cast this
  rw [hc]
  push_cast
  have : M = 22*((|b|+1)*l) := by unfold M; ring
  nlinarith

theorem count (hr : 1 ≤ r) (hl : 1 ≤ l) (hv : V ⊆ move c (box (2*r)))
    (h : ∀ x ∈ V, ∃ y, g.Near b y ∧ dist x y ≤ l) :
    (V.card : ℝ) ≤ 40000 * (|b|+1) * (r:ℝ)^2 * l := by
  let I := base g c r 1 ×ˢ base g c r 2
  let F := I.biUnion fun a => (column g l a).image fun m => (m,a)
  have hm : ∀ x ∈ V, g.cell x ∈ F := by
    intro x hx
    have hd := Window.Bridge.in_cube.mp (hv hx)
    rw [Nat.cast_mul,Nat.cast_two] at hd
    obtain ⟨y,hy,hxy⟩ := h x hx
    exact mem_biUnion.mpr ⟨_,mem_product.mpr ⟨g.mem_base hd 1,g.mem_base hd 2⟩,
      mem_image.mpr ⟨_,g.mem_column hl hy hxy,rfl⟩⟩
  have hb (i : Fin 3) : (base g c r i).card ≤ 27*r := by
    unfold base
    rw [Int.card_Icc]
    omega
  have hc := card_le_card_of_injOn g.cell hm (g.cell_injective.injOn)
  have hf : (F.card : ℝ) ≤ ∑ a ∈ I, ((column g l a).card : ℝ) := by
    exact_mod_cast card_biUnion_le.trans (sum_le_sum fun a _ => card_image_le)
  have hi : (I.card : ℝ) ≤ (27*r)*(27*r) := by
    unfold I
    rw [card_product]
    exact_mod_cast Nat.mul_le_mul (hb 1) (hb 2)
  have hp : 0 ≤ (|b|+1)*l := by positivity
  calc
    (V.card : ℝ) ≤ F.card := by exact_mod_cast hc
    _ ≤ I.card * (46*(|b|+1)*l) := by
      refine hf.trans ((sum_le_sum fun a _ => g.column_card hl a).trans_eq ?_)
      rw [sum_const,nsmul_eq_mul]
    _ ≤ ((27*r)*(27*r)) * (46*(|b|+1)*l) := mul_le_mul_of_nonneg_right hi (by positivity)
    _ = 33534 * ((r:ℝ)^2 * ((|b|+1)*l)) := by ring
    _ ≤ 40000 * ((r:ℝ)^2 * ((|b|+1)*l)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

end Graph

/-- Any part of the neighbourhoods of k graphs is sparse. -/
theorem Covered.thin {k : ℕ} {b : ℝ} {J : Finset Site} (h : Covered k b J) :
    Thin J (40000 * (|b|+1) * k) := by
  classical
  obtain ⟨g,hg⟩ := h
  intro c r l hr hl V hv hs
  let F (i : Fin k) := V.filter fun x => ∃ y, (g i).Near b y ∧ dist x y ≤ (l:ℝ)
  have hc : V ⊆ univ.biUnion F := by
    intro x hx
    obtain ⟨_,y,hy,hd⟩ := hs x hx
    obtain ⟨i,hi⟩ := hg y hy
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,y,hi,hd⟩⟩
  have hb : (V.card : ℝ) ≤ ∑ i, ((F i).card : ℝ) := by
    exact_mod_cast (card_le_card hc).trans card_biUnion_le
  refine hb.trans ((sum_le_sum fun i _ => (g i).count hr hl ((filter_subset _ _).trans hv)
    fun x hx => (mem_filter.mp hx).2).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
end
