module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Wick.Matching
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.MagneticIntegral
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Limit
public import NonzeroQFT.AngularVolume

/-! # Uniform square estimates in growing magnetic order -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Pairing Insertion Insertion.Wick
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

variable {ν : Law} {R p C : ℝ} {n : ℕ}

private theorem charge {u v d : ℝ} (hC : 0 < C) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hd : d ≤ u * v) : C * (1+d) / 2 ≤ ((C+1) * u) * ((C+1) * v) := by
  have hw := one_le_mul_of_one_le_of_one_le hu hv
  have hc : C ≤ (C+1)^2 := by nlinarith
  calc
    _ ≤ C * (2 * (u*v)) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC.le) zero_le_two
    _ = C * (u*v) := by ring
    _ ≤ (C+1)^2 * (u*v) := mul_le_mul_of_nonneg_right hc (zero_le_one.trans hw)
    _ = _ := by ring

/-- The vertex weights are evaluated at the original configuration, for
all orthogonal motions. Thus the square estimate needs no enlargement. -/
theorem PairBound.point (hh : PairBound ν R p C) (hν : IsFreeBoundaryState betaChi ν)
    (hR : 0 ≤ R) (hC : 0 < C) (g : SpinGroup 3) (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Function.Injective x) :
    |pointMoment ν R l (turn g ∘ x)| ≤
      (((n:ℝ)+1) * (C+1)) ^ n * magneticWeight p 1 x := by
  let y := site R ∘ (turn g ∘ x)
  let L := sameColor l (fun i j => twoPoint ν (y j - y i) / 2)
  let d := magneticVertex p 1 x
  have hw := magneticUnit_nonneg ν hR
  have hn (i j : Fin n) : 0 ≤ L i j := by
    unfold L sameColor
    split
    · exact div_nonneg (Threshold.twoPoint_nonneg hν _) zero_le_two
    · exact le_rfl
  have hD (i : Fin n) : 0 ≤ (C+1) * d i :=
    mul_nonneg (by positivity) (magneticVertex_nonneg _ _ _ _)
  have hb (i j : Fin n) (hij : i < j) :
      magneticUnit ν R * magneticUnit ν R * L i j ≤ ((C+1)*d i) * ((C+1)*d j) := by
    unfold L sameColor
    split
    · have hi : turn g (x j) ≠ turn g (x i) := by
        intro he
        apply hx.ne hij.ne.symm
        simpa only [Grid.turn_inv] using congrArg (turn g⁻¹) he
      have hg := hh _ _ hi
      rw [← Grid.turn_sub, Grid.turn_radius, ← Geometry.radius_neg, neg_sub] at hg
      rw [← sq, ← mul_div_assoc]
      exact (div_le_div_of_nonneg_right hg zero_le_two).trans
        (charge hC (one_le_magneticVertex _ _ _ _) (one_le_magneticVertex _ _ _ _)
          (magnetic_pair p 1 x hij.ne))
    · rw [mul_zero]
      exact mul_nonneg (hD i) (hD j)
  have hm := weighted_pairs hn (fun _ => hw) hD hb Finset.univ
  obtain ⟨hpos, hle⟩ := spinMoment_bound hν l y
  rw [pointMoment, abs_of_nonneg (mul_nonneg (pow_nonneg hw n) hpos)]
  refine (mul_le_mul_of_nonneg_left hle (pow_nonneg hw n)).trans ?_
  simpa only [Finset.prod_mul_distrib, Fin.prod_const, Fintype.card_fin, mul_pow, mul_assoc,
    magneticWeight] using hm

/-- On a common cube the integral is bounded by a fixed base raised
to the order. The base is polynomial in the order and in the volume. -/
theorem PairBound.square (hh : PairBound ν R p C) (hν : IsFreeBoundaryState betaChi ν)
    (hR : 0 ≤ R) (hC : 0 < C) (hp : 0 < p) (hu : p < 3/4)
    (g : SpinGroup 3) (l : Fin n → Fin 2) {L : Set (Point 2)} (hL : volume L ≠ ⊤) :
    let F := fun x : Config 2 n => pointMoment ν R l (turn g ∘ x) ^ 2
    let X := Set.univ.pi (fun _ : Fin n => L)
    IntegrableOn F X ∧ (∫ x in X, F x) ≤
      ((((n:ℝ)+1)*(C+1))^2 * (2*(n:ℝ)+4) * (((n:ℝ)+2)*rowCost (2*p) 1 L))^n := by
  intro F X
  let a := (((n:ℝ)+1)*(C+1)) ^ n
  have hmeas : Measurable F :=
    ((measurable_pointMoment ν R l).comp
      (Measurable.of_eval fun i =>
        (Grid.continuous_turn.comp (continuous_const.prodMk (continuous_apply i))).measurable)
      ).pow_const (2:ℕ)
  obtain ⟨hi, hb⟩ := magneticWeight_sq_box hp hu (L := fun _ : Fin n => L)
    (d := fun _ => 1) (fun _ => hL) (fun _ => one_pos) 1
  have he : ∀ᵐ x ∂(volume.restrict X), F x ≤ a ^ 2 * magneticWeight p 1 x ^ 2 := by
    filter_upwards [ae_restrict_of_ae (ae_injective_config n)] with x hx
    simpa only [F, a, mul_pow, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (hh.point hν hR hC g l hx) 2
  have hi' : IntegrableOn F X := by
    refine (hi.const_mul (a^2)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [he] with x hx
    exact (Real.norm_of_nonneg (sq_nonneg _)).le.trans hx
  refine ⟨hi', (integral_mono_ae hi' (hi.const_mul (a^2)) he).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq ?_
  simp only [Fin.prod_const, mul_pow, a, ← pow_mul, mul_assoc]
  rw [Nat.mul_comm n 2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
