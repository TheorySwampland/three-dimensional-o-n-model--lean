module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Scaled
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-! Construct the protective array by sampling one partner independently
at each original position. The array is formed before assigning signs.
Each protected array uses a distinct occurrence for every mark. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
open MeasureTheory NonGaussian Finset
open NonGaussian.Dipole.Label (Far)
open NonGaussian.Threshold (axial)
open Scaling.Thermal.Length.Return (Active)
open StatisticalMechanics.PhaseDiagram

structure Sampling (ν : ProbabilityMeasure (SpinConfiguration 2)) (D B : Finset Site)
    (s : ℕ) (g c A : ℝ) where
  first : ↥D → ℝ
  second : ↥D → ℝ
  weight : ↥D → ↥D → ℝ
  nonneg : ∀ x ∈ (B : Finset Site), ∀ hx : x ∈ D, ∀ d, 0 ≤ weight ⟨x,hx⟩ d
  sum : ∀ x : ↥D, x.val ∈ B → (∑ d, weight x d) = 1
  price : ∀ x : ↥D, x.val ∈ B → ∀ d, weight x d ≤ A * first x * second d
  support : ∀ x : ↥D, x.val ∈ B → ∀ d : ↥D, 0 < weight x d → Partner ν D s g x d
  input : Sparse first c
  output : Sparse second c

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D B : Finset Site}
    {s d j l m : ℕ} {g b c A ρ Z u C C₀ R H : ℝ}
    (p : Sampling ν D B s g c A)

def positions (x : Fin m → ↥D) : List Site := List.ofFn (fun i => (x i).val)

def Sampling.product (x v : Fin m → ↥D) := ∏ i, p.weight (x i) (v i)

theorem Sampling.probability {x : Fin m → ↥D} (hx : ∀ i, (x i).val ∈ B) :
    ∑ v, p.product x v = 1 := by
  rw [show p.product x = (fun v => ∏ i, p.weight (x i) (v i)) from rfl,
    ← Fintype.prod_sum (fun i => p.weight (x i))]
  exact prod_eq_one fun i _ => p.sum _ (hx i)

theorem Sampling.product_nonneg {x : Fin m → ↥D} (hx : ∀ i, (x i).val ∈ B) (v) :
    0 ≤ p.product x v := prod_nonneg fun i _ => p.nonneg _ (hx i) (x i).property _

theorem Sampling.estimate {x : Fin m → ↥D} (hx : ∀ i, (x i).val ∈ B) (v) :
    p.product x v ≤ A^m * mass p.first p.second x v := by
  refine (prod_le_prod₀ (s := univ)
    (fun i _ => p.nonneg _ (hx i) (x i).property (v i))
    (fun i _ => p.price (x i) (hx i) (v i))).trans_eq ?_
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mass,mul_assoc]

theorem Sampling.realize {x v : Fin m → ↥D} (hx : ∀ i, (x i).val ∈ B)
    (hv : 0 < p.product x v) (hi : Function.Injective (fun i => (x i).val)) :
    ∃ f : Site → Site, (positions x).map f = positions v ∧
      ∀ z ∈ positions x, Partner ν D s g z (f z) := by
  let f := Function.extend (fun i => (x i).val) (fun i => (v i).val) id
  have he (i) : f (x i) = v i := hi.extend_apply _ _ i
  refine ⟨f,?_,?_⟩
  · simp only [positions,List.map_ofFn,Function.comp_def,he]
  intro z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  rw [he]
  refine p.support (x i) (hx i) (v i) (lt_of_le_of_ne
    (p.nonneg _ (hx i) (x i).property _) ?_)
  intro h
  exact hv.ne' (prod_eq_zero (mem_univ i) h.symm)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I}
    {W N : List Site} {x : Fin m → ↥D}

theorem Outside.perm {L T : List Site} (h : Outside ν u l L W N H)
    (hp : L.Perm T) : Outside ν u l T W N H := by
  rcases h with h|⟨a,d,rfl,rfl,hs,rfl⟩
  · exact .inl h
  exact .inr ⟨a,d,rfl,rfl,fun z hz => hs z (hp.mem_iff.mpr hz),rfl⟩

structure Controls (ν : ProbabilityMeasure (SpinConfiguration 2))
    (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : Site → I) (D : Finset Site)
    (m s l : ℕ) (b g u C : ℝ) : Prop where
  full : ∀ z ∈ D, q (P z) = 1
  spacing : 0 < l
  unit : 0 < u
  place : ∀ {X Y W N : List Site} {H : ℝ} {f : Site → Site}, 0 ≤ H →
    Outside ν u l (X++Y) W N H → (X++Y).Pairwise (Far l) →
    X.length+Y.length ≤ m → X.length = Y.length+1 →
    (∀ z ∈ X++Y, z ∈ D) → (∀ z ∈ W, z ∈ D) → (∀ z ∈ N, z ∈ D) →
    (∀ z ∈ X, Partner ν D s g z (f z)) → Placement G q P b g H C X Y (X.map f) W N

theorem Guard.controls (h : Guard ν m j s d l b g ρ Z)
    (hν : Active ν) (hk : Bulk ν G q P D m)
    (hfree : Profile ν m (2^j) s b u C₀) (hb : 0 ≤ b) (hu : axial ν (2^j) ≤ u)
    (hC₀ : 0 ≤ C₀) (hR : 1 ≤ R) (hrate : u ≤ R*g) (hC : 2*C₀*R^2 ≤ C) (hp : 16^m ≤ C) :
    Controls ν G q P D m s l b g u C :=
  ⟨hk.full,h.spacing,(hν.axial_pos _).trans_le hu,
    fun {_ _ _ _ _ _} => h.placement hν hk hfree hb hu hC₀ hR hrate hC hp⟩

theorem Sampling.prepared (h : Controls ν G q P D m s l b g u C)
    (hH : 0 ≤ H) (he : Outside ν u l (positions x) W N H)
    (hw : ∀ z ∈ W, z ∈ D) (hn : ∀ z ∈ N, z ∈ D)
    (hx : ∀ i, (x i).val ∈ B) (hs : Pairwise (fun i j => (l:ℝ) ≤ dist (x i).val (x j).val)) :
    Prepared G q (fun i : ↥D => P i) p.first p.second b g H C A x (W.map P) (N.map P) := by
  have hi : Function.Injective (fun i => (x i).val) := by
    intro i j he
    by_contra hne
    exact NearLeg.Label.far_ne h.spacing (hs hne) he
  have hz : (positions x).Pairwise (Far l) := List.pairwise_ofFn.mpr fun {_ _} hij =>
    hs (ne_of_lt hij)
  intro U V hsplit hlen
  have hs' : ((positions x).map P).Perm (U++V) := by
    rw [positions,List.map_ofFn]
    exact hsplit
  obtain ⟨X,Y,hXY,rfl,rfl⟩ := pull_split hs'
  rw [List.length_map,List.length_map] at hlen
  have hm := hXY.length_eq
  rw [positions,List.length_ofFn,List.length_append] at hm
  have hD (z) (hz : z ∈ X++Y) : z ∈ D := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (hXY.mem_iff.mpr hz)
    exact (x i).property
  refine ⟨p.product x,p.product_nonneg hx,p.probability hx,p.estimate hx,?_⟩
  intro v hv
  obtain ⟨f,hf,hp'⟩ := p.realize hx hv hi
  have h₀ : Stock (positions x) X := ⟨Y,hXY⟩
  have h₁ := (h₀.map P).append ((h₀.map f).map P)
  rw [hf,positions,positions,List.map_ofFn,List.map_ofFn] at h₁
  refine ⟨_,h₁,?_⟩
  exact (h.place (f := f) hH (he.perm hXY)
    (hXY.pairwise hz Far.symm) hm.ge hlen hD hw hn
    (fun z hz => hp' z (h₀.mem hz))).estimate

theorem average_tariff {u C : ℝ} (hu : 0 < u)
    (h : (∑ a ∈ D, ∑ e ∈ D, twoPoint ν (a-e)) ≤ (C-1)*(D.card:ℝ)^2*u) :
    (∑ a : ↥D, ∑ e : ↥D, (u + twoPoint ν (a.val-e.val))/u) ≤ C*(D.card:ℝ)^2 := by
  have he : (∑ a : ↥D, ∑ e : ↥D, twoPoint ν (a.val-e.val)) =
      ∑ a ∈ D, ∑ e ∈ D, twoPoint ν (a-e) := by
    rw [← sum_coe_sort D]
    exact sum_congr rfl fun x _ => sum_coe_sort D (fun y => twoPoint ν (x.val-y))
  simp only [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,he]
  rw [div_le_iff₀ hu]
  linarith only [h]

def Sampling.screen (h : Controls ν G q P D m s l b g u C) (hν : Active ν)
    (ha : 0 ≤ A)
    (hmean : (∑ a ∈ D, ∑ e ∈ D, twoPoint ν (a-e)) ≤ (C-1)*(D.card:ℝ)^2*u) (t : Site) :
    Screen G q D B P m l t b g C A c := by
  have hu' := h.unit
  have hh (a e : ↥D) : 0 ≤ (u + twoPoint ν (a.val-e.val))/u :=
    div_nonneg (add_nonneg hu'.le (hν.twoPoint_nonneg _)) hu'.le
  refine ⟨p.first,p.second,(fun a e => (u + twoPoint ν (a.val-e.val))/u),
    p.input,p.output,h.full,ha,hh,average_tariff hu' hmean,?_,?_⟩
  · intro x hv
    exact p.prepared (x := x) (W := []) (N := []) h
      zero_le_one (.inl ⟨rfl,rfl,rfl⟩) (by simp) (by simp) hv.1 hv.2.1
  intro a e x hv
  have ho : Outside ν u l (positions x) [e.val] [a.val] ((u + twoPoint ν (a.val-e.val))/u) := by
    refine .inr ⟨_,_,rfl,rfl,?_,rfl⟩
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact ⟨Far.symm (hv.2.2.2 i),Far.symm (hv.2.2.1 i)⟩
  exact p.prepared (x := x) h (hh a e) ho
    (fun _ hx => (List.mem_singleton.mp hx).symm ▸ e.property)
    (fun _ hx => (List.mem_singleton.mp hx).symm ▸ a.property) hv.1 hv.2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

/-! Uniform sampling on the actual observation window. The two coarse
probability weights have mass at most one, including when the cube
passes through the boundary. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
open MeasureTheory NonGaussian Finset Critical
open NonGaussian.Encounter (cube mem_cube cube_card)
open StatisticalMechanics.PhaseDiagram

variable {D B V : Finset Site} {x y o : Site} {s n : ℕ} {g c A : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

def uniformOn (D B : Finset Site) (x : ↥D) : ℝ :=
  if x.val ∈ B then (B.card:ℝ)⁻¹ else 0

theorem uniformOn_nonneg (D B : Finset Site) (x : ↥D) : 0 ≤ uniformOn D B x := by
  unfold uniformOn
  split <;> positivity

theorem uniformOn_sum (D B : Finset Site) :
    (∑ x, uniformOn D B x) = ((D∩B).card:ℝ) * (B.card:ℝ)⁻¹ := by
  rw [← filter_mem_eq_inter]
  unfold uniformOn
  rw [sum_coe_sort D (fun x => if x ∈ B then (B.card:ℝ)⁻¹ else 0),
    ← sum_filter,sum_const,nsmul_eq_mul]

theorem uniformOn_sparse (D : Finset Site) (hb : B.Nonempty) (hc : (B.card:ℝ)⁻¹ ≤ c) :
    Sparse (uniformOn D B) c := by
  have hp : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr hb
  refine ⟨uniformOn_nonneg _ _,?_,?_⟩
  · rw [uniformOn_sum,← div_eq_mul_inv,div_le_one hp]
    exact Nat.cast_le.mpr (card_le_card (inter_subset_right ..))
  intro x
  unfold uniformOn
  split
  · exact hc
  exact le_trans (by positivity) hc

def Sampling.of_sets (D B V : Finset Site) (T : Site → Finset Site)
    (hb : B.Nonempty) (hv : V.Nonempty)
    (hc : (B.card:ℝ)⁻¹ ≤ c) (hc' : (V.card:ℝ)⁻¹ ≤ c)
    (ha : 0 ≤ A)
    (hn : ∀ x ∈ B, x ∈ D → (T x).Nonempty)
    (hp : ∀ x ∈ B, x ∈ D → ∀ y ∈ T x, y ∈ V ∧ Partner ν D s g x y)
    (hA : ∀ x ∈ B, x ∈ D → (B.card:ℝ) * V.card ≤ A * (T x).card) :
    Sampling ν D B s g c A := by
  have h₁ : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr hb
  have h₂ : 0 < (V.card:ℝ) := by exact_mod_cast card_pos.mpr hv
  refine ⟨uniformOn D B,uniformOn D V,(fun x => uniformOn D (T x)),?_,?_,?_,?_,
    uniformOn_sparse _ hb hc,uniformOn_sparse _ hv hc'⟩
  · exact fun _ _ _ y => uniformOn_nonneg _ _ y
  · intro x hx
    have hs : T x ⊆ D := fun _ hy => (hp _ hx x.property _ hy).2.inside
    have ht : 0 < ((T x).card:ℝ) := by exact_mod_cast card_pos.mpr (hn _ hx x.property)
    rw [uniformOn_sum,inter_eq_right.mpr hs,mul_inv_cancel₀ ht.ne']
  · intro x hx y
    by_cases hy : y.val ∈ T x
    · have ht : 0 < ((T x).card:ℝ) := by exact_mod_cast card_pos.mpr (hn _ hx x.property)
      have hv' := (hp _ hx x.property _ hy).1
      simp only [uniformOn,ite_eq_left hy,ite_eq_left hx,ite_eq_left hv']
      rw [mul_assoc,← mul_inv,← div_eq_mul_inv,← one_div,div_le_div_iff₀ ht
        (mul_pos h₁ h₂),one_mul]
      exact hA _ hx x.property
    rw [uniformOn,ite_eq_right hy]
    exact mul_nonneg (mul_nonneg ha (uniformOn_nonneg ..)) (uniformOn_nonneg ..)
  intro x hx y hy
  by_cases he : y.val ∈ T x
  · exact (hp _ hx x.property _ he).2
  simp [uniformOn,he] at hy

def enlarge (o : Site) (n s : ℕ) := cube (fun i => o i - (2*s:ℕ)) (n+4*s)

theorem mem_enlarge (hx : x ∈ cube o n) (hy : dist y x ≤ ((2*s:ℕ):ℝ)) :
    y ∈ enlarge o n s := by
  rw [dist_eq_norm,← mem_box_norm] at hy
  simp only [box,Fintype.mem_piFinset,mem_Icc,Pi.sub_apply] at hy
  refine mem_cube.mpr fun i => ?_
  have h₁ := mem_cube.mp hx i
  have h₂ := hy i
  omega

theorem Sampling.of_pool {F : Finset Site} {f : Site → Site → Site}
    (hn : 1 ≤ n) (hs : 4*s ≤ n)
    (hc : ((n:ℝ)^3)⁻¹ ≤ c) (ha : 0 ≤ A) (hF : F.Nonempty)
    (hi : ∀ x, Function.Injective (f x))
    (h : ∀ x ∈ D, ∀ z ∈ F, Partner ν D s g x (f x z))
    (hA : (n:ℝ)^3 * (8*(n:ℝ)^3) ≤ A * F.card) :
    Nonempty (Sampling ν D (cube o n) s g c A) := by
  have hb : (cube o n).Nonempty := card_pos.mp (by rw [cube_card];positivity)
  have hv : (enlarge o n s).Nonempty := card_pos.mp (by rw [enlarge,cube_card];positivity)
  have hc₁ : ((cube o n).card:ℝ)⁻¹ ≤ c := by
    rw [cube_card,Nat.cast_pow]
    exact hc
  have hc₂ : ((enlarge o n s).card:ℝ)⁻¹ ≤ c := by
    rw [enlarge,cube_card,Nat.cast_pow]
    refine le_trans ?_ hc
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_left (Nat.le_add_right n (4*s)) 3)
  refine ⟨Sampling.of_sets D _ _ (fun x => F.image (f x)) hb hv hc₁ hc₂ ha
    (fun x _ _ => hF.image (f x)) ?_ ?_⟩
  · intro x hx hd y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have hp := h _ hd _ hz
    exact ⟨mem_enlarge hx hp.upper,hp⟩
  intro x _ _
  rw [card_image_of_injective _ (hi x),cube_card,enlarge,cube_card,Nat.cast_pow,Nat.cast_pow]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ (n:ℝ)^3)) hA
  have ht : n+4*s ≤ 2*n := by omega
  exact (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr ht) 3).trans_eq
    (by push_cast;ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

/-! A common pool of protected displacements. Select a dyadic interval
for the free two-point response on a positive octant. Coordinate
reflections point the displacements into the observation tile, even at a
corner, without changing that response. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
open MeasureTheory NonGaussian Finset Critical
open NonGaussian.Encounter (cube mem_cube cube_card)
open NonGaussian.Threshold (axial)
open NonGaussian.Dipole.Label (Far)
open Scaling.Thermal.Length.Return (Active)
open StatisticalMechanics.PhaseDiagram
open Jump (tile mem_tile)

variable {s t k : ℕ} {x y z o : Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {g c A : ℝ}

def octant (s : ℕ) := cube (fun _ => s) s

def inward (z x y : Site) : Site := fun i =>
  if x i ≤ z i then x i + y i else x i - y i

theorem inward_injective (z x : Site) : Function.Injective (inward z x) := by
  intro y u h
  funext i
  have hi := congrFun h i
  unfold inward at hi
  split at hi <;> omega

theorem inward_abs (z x y : Site) (i : Fin 3) : |(x - inward z x y) i| = |y i| := by
  rw [Pi.sub_apply,inward]
  split
  · rw [show x i - (x i + y i) = -y i by ring,abs_neg]
  rw [show x i - (x i - y i) = y i by ring]

theorem inward_inside (ht : 2*s ≤ 3*t) (hx : x ∈ tile t z) (hy : y ∈ octant s) :
    inward z x y ∈ tile t z := by
  rw [mem_tile,box,Fintype.mem_piFinset] at hx ⊢
  intro i
  have h₁ := hx i
  have h₂ := mem_cube.mp hy i
  simp only [mem_Icc,Pi.sub_apply,inward] at h₁ ⊢
  split <;> omega

theorem inward_distance (hy : y ∈ octant s) (x z : Site) :
    Far s (inward z x y) x ∧ dist (inward z x y) x ≤ ((2*s : ℕ) : ℝ) := by
  rw [Far,dist_comm (inward z x y) x,dist_eq_norm]
  constructor
  · refine le_trans ?_ (norm_le_pi_norm _ 0)
    rw [Int.norm_eq_abs,← Int.cast_abs,inward_abs]
    have h₁ : (s:ℤ) ≤ y 0 := (mem_cube.mp hy 0).1
    exact_mod_cast h₁.trans (le_abs_self _)
  rw [← mem_box_norm,box,Fintype.mem_piFinset]
  intro i
  have h₁ := mem_cube.mp hy i
  rw [mem_Icc,Pi.sub_apply,inward]
  split <;> omega

theorem inward_value (hν : Active ν) (z x y : Site) :
    twoPoint ν (x-inward z x y) = twoPoint ν y := by
  refine (hν.magnetic_order.abs_coord _).symm.trans ?_
  simp only [inward_abs]
  exact hν.magnetic_order.abs_coord y

theorem octant_bounds (hν : Active ν) (hy : y ∈ octant s) :
    axial ν (6*s) ≤ twoPoint ν y ∧ twoPoint ν y ≤ axial ν s := by
  have h₀ := mem_cube.mp hy 0
  have h₁ := mem_cube.mp hy 1
  have h₂ := mem_cube.mp hy 2
  constructor
  · apply hν.magnetic_order.axis_le
    rw [Fin.sum_univ_three]
    omega
  apply hν.magnetic_order.le_axis
  refine le_trans ?_ (norm_le_pi_norm _ 0)
  rw [Int.norm_eq_abs,← Int.cast_abs]
  exact_mod_cast (show (s:ℤ) ≤ y 0 from h₀.1).trans (le_abs_self _)

def interval (ν : ProbabilityMeasure (SpinConfiguration 2)) (s j : ℕ) :=
  (octant s).filter fun y =>
    2^j * axial ν (6*s) ≤ twoPoint ν y ∧ twoPoint ν y ≤ 2^(j+1) * axial ν (6*s)

private theorem dyadic {a b : ℝ} (ha : 0 ≤ a) (hl : a ≤ b) (hu : b ≤ 2^k*a) :
    ∃ j ∈ range (k+1), 2^j*a ≤ b ∧ b ≤ 2^(j+1)*a := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul] at hu
    exact ⟨0,by simp,by simpa using hl,by norm_num;linarith⟩
  | succ k ih =>
    by_cases he : b ≤ 2^k*a
    · obtain ⟨i,hi,ht⟩ := ih he
      exact ⟨i,mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self _)),ht⟩
    exact ⟨k,mem_range.mpr (by omega),(not_le.mp he).le,hu⟩

theorem abundant (hν : Active ν) (h : axial ν s ≤ 2^k * axial ν (6*s)) :
    ∃ i ∈ range (k+1), s^3 ≤ (k+1) * (interval ν s i).card := by
  obtain ⟨i,hi,he⟩ := exists_max_image (range (k+1)) (fun i => (interval ν s i).card)
    ⟨0,mem_range.mpr (by omega)⟩
  have h₀ : octant s ⊆ (range (k+1)).biUnion (interval ν s) := by
    intro y hy
    obtain ⟨hl,hu⟩ := octant_bounds hν hy
    obtain ⟨j,hj,hd⟩ := dyadic (hν.axial_nonneg _) hl (hu.trans h)
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hy,hd⟩⟩
  have hh := (card_le_card h₀).trans card_biUnion_le
  rw [octant,cube_card] at hh
  refine ⟨i,hi,hh.trans ?_⟩
  simpa only [card_range,smul_eq_mul] using sum_le_card_nsmul _ _ _ he

structure Pool (ν : ProbabilityMeasure (SpinConfiguration 2)) (s k : ℕ) (g : ℝ) where
  points : Finset Site
  size : s^3 ≤ (k+1) * points.card
  inside : points ⊆ octant s
  price : ∀ y ∈ points, g/4 ≤ twoPoint ν y ∧ twoPoint ν y ≤ g/2
  lower : 2 * axial ν (6*s) ≤ g
  upper : g ≤ 4 * axial ν s

theorem find_pool (hν : Active ν) (hs : 1 ≤ s) (h : axial ν s ≤ 2^k * axial ν (6*s)) :
    ∃ g, Nonempty (Pool ν s k g) := by
  obtain ⟨i,_,hi⟩ := abundant hν h
  let g := 4 * (2^i * axial ν (6*s))
  have hp := hν.axial_pos (6*s)
  have he (y) (hy : y ∈ interval ν s i) : g/4 ≤ twoPoint ν y ∧ twoPoint ν y ≤ g/2 := by
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hy
    rw [pow_succ] at hu
    unfold g
    constructor <;> linarith only [hl,hu]
  refine ⟨g,⟨interval ν s i,hi,filter_subset _ _,he,?_,?_⟩⟩
  · have ht := one_le_pow₀ (n := i) (by norm_num : (1:ℝ) ≤ 2)
    unfold g
    linarith only [hp,mul_le_mul_of_nonneg_right ht hp.le]
  have hh : 0 < s := hs
  have hx : (interval ν s i).Nonempty := card_pos.mp
    (Nat.pos_of_mul_pos_left ((pow_pos hh 3).trans_le hi))
  obtain ⟨y,hy⟩ := hx
  linarith only [(he _ hy).1,(octant_bounds hν (mem_filter.mp hy).1).2]

theorem Pool.partner (p : Pool ν s k g) (hν : Active ν) (ht : 2*s ≤ 3*t)
    (hx : x ∈ tile t z) (hy : y ∈ p.points) :
    Partner ν (tile t z) s g x (inward z x y) := by
  have hh := p.inside hy
  have hd := inward_distance hh x z
  refine ⟨inward_inside ht hx hh,hd.1,hd.2,?_,?_⟩
  · rw [inward_value hν]
    exact (p.price _ hy).1
  rw [inward_value hν]
  exact (p.price _ hy).2

theorem Pool.sampling (p : Pool ν s k g) (hν : Active ν) (ht : 2*s ≤ 3*t)
    {n M : ℕ} (hn : n = M*s) (hs : 1 ≤ s) (hM : 4 ≤ M)
    (hc : ((n:ℝ)^3)⁻¹ ≤ c)
    (ha : 8*(k+1:ℝ)*(M:ℝ)^3*(n:ℝ)^3 ≤ A) (o : Site) (z : Site) :
    Nonempty (Sampling ν (tile t z) (cube o n) s g c A) := by
  have hs' : 0 < s := hs
  have hm : 0 < M := by omega
  have hn' : 1 ≤ n := by rw [hn];exact Nat.mul_pos hm hs'
  have hp : p.points.Nonempty := card_pos.mp
    (Nat.pos_of_mul_pos_left ((pow_pos hs' 3).trans_le p.size))
  refine Sampling.of_pool (f := inward z) hn' (by rw [hn];exact Nat.mul_le_mul_right _ hM) hc
    (le_trans (by positivity) ha) hp (inward_injective z)
    (fun _ hx _ hy => p.partner hν ht hx hy) ?_
  have hl : (s:ℝ)^3 ≤ (k+1:ℝ) * p.points.card := by exact_mod_cast p.size
  calc
    _ = 8 * (M:ℝ)^3 * (n:ℝ)^3 * (s:ℝ)^3 := by rw [hn];push_cast;ring
    _ ≤ 8 * (M:ℝ)^3 * (n:ℝ)^3 * ((k+1:ℝ)*p.points.card) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = 8*(k+1:ℝ)*(M:ℝ)^3*(n:ℝ)^3 * p.points.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

/-! Interior estimates at each dyadic displacement. These estimates
do not prescribe the order of the large subdivision, which will be
chosen after the response constants. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
open MeasureTheory NonGaussian
open Qualification (amplitude)
open NonGaussian.Threshold (axial)
open NearLeg (width)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open StatisticalMechanics.PhaseDiagram
open Jump (tile)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

def Factory (ν : ProbabilityMeasure (SpinConfiguration 2))
    (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : Site → I) (z : Site)
    (t m k : ℕ) (ρ Z F : ℝ) : Prop :=
  ∀ (j s d l : ℕ) (b g C R : ℝ),
    k*2^j ≤ s → 4*s ≤ t → 120*s ≤ d → d+4*s ≤ l →
    0 < g → 2*axial ν (6*s) ≤ g → 2*axial ν d ≤ threshold m*g →
    9*amplitude ν (2^j/4) ≤ b → 9*Z*width ν ρ j ≤ b →
    1 ≤ R → Z*axial ν (2^j) ≤ R*g → F*R^2 ≤ C → 16^m ≤ C →
    Controls ν G q P (tile t z) m s l b g (Z*axial ν (2^j)) C

variable {ρ : ℝ}

theorem free_factory (hρ : 0 ≤ ρ) (hh : ρ < 3) (m : ℕ) :
    ∃ k : ℕ, 72 ≤ k ∧ ∃ Z ≥ (1:ℝ), ∃ F ≥ (1:ℝ), ∀ (β : Band) (t : ℕ)
      {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
      {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I} {z : Site},
    Bulk (XY.freeState β) G q P (tile t z) m →
      Factory (XY.freeState β) G q P z t m k ρ Z F := by
  obtain ⟨k,_,C₀,hC₀,hp⟩ := profile m
  obtain ⟨Z,hZ,hz⟩ := Axis.uniform hρ hh
  refine ⟨max 72 (k+2),le_max_left ..,Z,hZ,2*C₀,
    one_le_mul_of_one_le_of_one_le (by norm_num) hC₀,?_⟩
  intro β t I E _ _ _ G q P z hk j s d l b g C R hs _ hd hl hg hu ha hb hw hr hrate hC h16
  let ν := XY.freeState (β:ℝ)
  have hν : Active ν := Active.band β
  have hw' := Ratio.Window.width_pos hν ρ j
  have h₁ : width ν ρ j ≤ b/9 := by
    rw [le_div_iff₀' (by norm_num)]
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 9) hZ)
      hw'.le).trans hw
  have hp' : Profile ν m (2^j) s (9*(b/9)) (Z*axial ν (2^j)) C₀ := hp hν ((Nat.mul_le_mul_right _ (le_max_right ..)).trans hs) hZ
    (hz β (2^j) j) ((le_div_iff₀' (by norm_num : (0:ℝ)<9)).mpr hb) h₁
  rw [mul_div_cancel₀ _ (by norm_num : (9:ℝ) ≠ 0)] at hp'
  have hb' : 0 ≤ b := by linarith only [hb,hν.amplitude_pos (2^j/4)]
  have hguard : Guard ν m j s d l b g ρ Z := by
    refine ⟨(Nat.mul_le_mul_right _ (le_max_left ..)).trans hs,hd,hl,hg,hu,ha,hz β _ _,?_⟩
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (zero_le_one.trans hZ)
      (by norm_num : (1:ℝ) ≤ 9)) hw'.le).trans hw
  exact hguard.controls hν hk hp' hb'
    (le_mul_of_one_le_left (hν.axial_nonneg _) hZ) (zero_le_one.trans hC₀) hr hrate hC h16

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
