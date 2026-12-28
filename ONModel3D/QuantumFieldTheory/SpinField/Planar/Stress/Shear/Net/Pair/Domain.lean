module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Estimate
import NonzeroQFT.AngularVolume
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A pair of physical windows and its pullbacks into the exterior
of a normalized ball. All support estimates are strict. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open QFTInfra.CFT
open Scaling.Collision (HasProducts)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {n m : ℕ}

open Multiple.Expansion.Window (Block)
open Shear.Positive (Magnetic Points Proper)
open Insertion.Radial (state inv_ne inv_radius inv_injective)
open Stress.Geometry

variable {x : Point 2} {r : Spacing} {f g : RealTest}

open Window (unitTest unit_support raw)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationConfigEquiv
  rotationConfigEquiv_apply measurePreserving_rotationConfigEquiv)

def block (f g : RealTest) (i : Fin 2) : Block := ⟨2,![i,i],![f,g]⟩

theorem raw_block (hm : HasProducts μ) (f g : RealTest) (i : Fin 2) :
    raw hm (block f g i) = probe hm f g i := by
  unfold raw probe
  congr 1
  funext j
  fin_cases j <;> rfl

structure Far (x : Point 2) (r : Spacing) (f g : RealTest) : Prop where
  left : HasCompactSupport ⇑f
  right : HasCompactSupport ⇑g
  apart : Disjoint (tsupport ⇑f) (tsupport ⇑g)
  first : ∀ y ∈ tsupport ⇑f, r.val < radius (y-x)
  second : ∀ y ∈ tsupport ⇑g, r.val < radius (y-x)

def relative (x : Point 2) (y : Config 2 2) : Points :=
  (inversion (y 0 - x), inversion (y 1 - x))

def weight (Δ : ℝ) (v : Points) : ℝ := radius v.1 ^ (2*Δ) * radius v.2 ^ (2*Δ)

theorem weight_nonneg (Δ : ℝ) (v : Points) : 0 ≤ weight Δ v :=
  mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

def Supported (f g : RealTest) (y : Config 2 2) : Prop :=
  y 0 ∈ tsupport ⇑f ∧ y 1 ∈ tsupport ⇑g

theorem Far.proper (h : Far x r f g) {y : Config 2 2} (hy : Supported f g y) :
    Proper (relative x y).1 (relative x y).2 := by
  have hn (p : Point 2) (hp : r.val < radius (p-x)) : p - x ≠ 0 := by
    intro hz
    have hpos := r.property.trans hp
    rw [hz] at hpos
    norm_num [radius] at hpos
  exact ⟨inv_ne (hn _ (h.first _ hy.1)), inv_ne (hn _ (h.second _ hy.2)),
    inv_injective.ne (fun e => Set.disjoint_left.mp h.apart hy.1
      ((sub_left_inj.mp e).symm ▸ hy.2))⟩

theorem Far.fits (h : Far x r f g) {y : Config 2 2} (hy : Supported f g y) :
    Positive.Fits (relative x y).1 (relative x y).2 r.val := by
  have hi (p : Point 2) (hp : r.val < radius (p-x)) :
      r.val * radius (inversion (p-x)) < 1 := by
    have hpos := r.property.trans hp
    have hne : p-x ≠ 0 := by intro hz; rw [hz] at hpos; norm_num [radius] at hpos
    rw [inv_radius hne, ← div_eq_mul_inv]
    exact (div_lt_one hpos).mpr hp
  exact ⟨h.proper hy, hi _ (h.first _ hy.1), hi _ (h.second _ hy.2)⟩

def turnPair (x : Point 2) (i : Fin 4) (s : Bool) (y : Config 2 2) : Config 2 2 :=
  move x i s ∘ y

theorem move_injective (x : Point 2) (i : Fin 4) (s : Bool) :
    Function.Injective (move x i s) := by
  intro y u he
  unfold move at he
  have hw := add_right_cancel he
  apply_fun (frame i s).transpose.mulVec at hw
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, frame_orthogonal,
    Matrix.one_mulVec, Matrix.one_mulVec] at hw
  exact sub_left_inj.mp hw

theorem moved_support (x : Point 2) (i : Fin 4) (s : Bool)
    (hf : HasCompactSupport ⇑f) :
    tsupport ⇑(moved x i s f) ⊆ move x i s '' tsupport ⇑f := by
  have hc : Continuous (move x i s) := by
    unfold move
    exact (continuous_const.matrix_mulVec (continuous_id.sub continuous_const)).add continuous_const
  refine closure_minimal ?_ (hf.image hc).isClosed
  intro y hy
  let v := (frame i s).transpose.mulVec (y-x) + x
  have he : move x i s v = y := by
    have hQ := frame_reverse i s
    rw [Matrix.transpose_transpose] at hQ
    unfold move v
    rw [add_sub_cancel_right, Matrix.mulVec_mulVec, hQ,
      Matrix.one_mulVec, sub_add_cancel]
  refine ⟨v, subset_tsupport f ?_, he⟩
  have hs := Function.mem_support.mp hy
  rwa [← he, moved_apply] at hs

theorem moved_compact (x : Point 2) (i : Fin 4) (s : Bool) (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(moved x i s f) := by
  have hc : Continuous (move x i s) := by
    unfold move
    exact (continuous_const.matrix_mulVec (continuous_id.sub continuous_const)).add continuous_const
  exact (hf.image hc).of_isClosed_subset (isClosed_tsupport _) (moved_support _ _ _ hf)

theorem Far.moved (h : Far x r f g) (i : Fin 4) (s : Bool) :
    Far x r (Net.moved x i s f) (Net.moved x i s g) := by
  refine ⟨moved_compact _ _ _ h.left, moved_compact _ _ _ h.right,
    (Set.disjoint_image_of_injective (move_injective x i s) h.apart).mono
      (moved_support _ _ _ h.left) (moved_support _ _ _ h.right), ?_, ?_⟩
  · intro y hy
    obtain ⟨u,hu,rfl⟩ := moved_support _ _ _ h.left hy
    rw [move, add_sub_cancel_right, radius_mulVec (frame_orthogonal i s)]
    exact h.first u hu
  · intro y hy
    obtain ⟨u,hu,rfl⟩ := moved_support _ _ _ h.right hy
    rw [move, add_sub_cancel_right, radius_mulVec (frame_orthogonal i s)]
    exact h.second u hu

theorem integral_turn (x : Point 2) (i : Fin 4) (s : Bool) (F : Config 2 2 → ℝ) :
    (∫ y, F (turnPair x i s y)) = ∫ y, F y := by
  let e : Config 2 2 ≃L[ℝ] Config 2 2 := rotationConfigEquiv (frame i s) (frame_orthogonal i s)
  let w := fun _ : Fin 2 => x
  have hp := (measurePreserving_rotationConfigEquiv (n := 2) _ (frame_orthogonal i s)).integral_comp'
    (f := e.toHomeomorph.toMeasurableEquiv) (fun y => F (y+w))
  change (∫ y, F (e y + w)) = _ at hp
  have he : turnPair x i s = fun y => e (y-w) + w := by
    funext y j
    simp only [turnPair, Function.comp_apply, move, Pi.add_apply, e, rotationConfigEquiv_apply,
      Pi.sub_apply, w]
  rw [he, integral_sub_right_eq_self (fun y => F (e y + w)) w, hp, integral_add_right_eq_self]

theorem integral_unscale (x : Point 2) (r : Spacing) (F : Config 2 2 → ℝ) :
    (∫ y, F y) = (r.val ^ 6)⁻¹ * ∫ y : Config 2 2, F (r.val⁻¹ • (y - fun _ => x)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 2)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 2 => (volume : Measure (Point 2)))
  have hd : Module.finrank ℝ (Config 2 2) = 6 := by
    change Module.finrank ℝ (Fin 2 → Point 2) = 6
    rw [Module.finrank_pi_fintype]
    norm_num [Point]
  rw [integral_sub_right_eq_self (fun y => F (r.val⁻¹ • y)) (fun _ => x),
    Measure.integral_comp_smul_of_nonneg volume F _ (hR := (inv_pos.mpr r.property).le),
    hd, inv_pow, inv_inv, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero _ r.property.ne')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair
end
