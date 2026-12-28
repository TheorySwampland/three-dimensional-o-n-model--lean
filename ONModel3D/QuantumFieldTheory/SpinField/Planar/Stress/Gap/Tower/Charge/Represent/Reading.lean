module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Covariant.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Acts

/-!
# Charges on the quotient detected by the two-point pairing

Fix a positive unit displacement along the normal. Pairing with the
reflected test vector separates the carrier. Linearity of the input
slot follows from the actual three-point readings before the continuum
limit, with the measuring tensor kept at a disjoint point.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Tier.Ward (Velocity)
open Grading (Action)
open scoped Topology ContDiff

variable {E : Type} [AddCommGroup E] [Module ℝ E] {ι : Type}
    {τ : Fin 3 × Fin 3 → ι} {H : PointSource.Collection ι}

open Tier (Space basis)
open Construction.Response (mesh mesh_vanishing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {P : System ν z n E} {Y : ι → PointSource n} {ρ : P.carrier → ι}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ} {v : Velocity} {x x' : P.carrier}

private theorem cons_one {α : Type} (a b : α) :
    (Fin.cons a ![b] : Fin 2 → α) = ![a,b] := by
  funext i
  fin_cases i <;> rfl

private theorem cons_two {α : Type} (a b c : α) :
    (Fin.cons a ![b,c] : Fin 3 → α) = ![a,b,c] := by
  funext i
  fin_cases i <;> rfl

theorem pairing_eq (R : Readings P) (hH : PointSource.Joint ν Y H)
    (hρ : ∀ x, (Y (ρ x)).X = (P.quotient.source x).X)
    {u : Space} (hu : u ≠ 0) (x y : P.carrier) :
    H 2 ![ρ x, ρ y] ![0,point u] = R.G u x y := by
  have h₀ := (map_ne_zero_iff point point.injective).mpr hu
  have hi : Function.Injective (![0,point u] : Config 2 2) :=
    Matrix.injective_pair_iff_ne.mpr h₀.symm
  have hm := Compact.representatives (mesh_vanishing.comp R.growing) (![0,point u] : Config 2 2)
  change _ = R.entry (point u) x y
  rw [Readings.entry, ite_eq_right h₀]
  refine tendsto_nhds_unique (hH.tendsto ![ρ x,ρ y] hi hm)
    ((R.joint.tendsto ![(x:E),(y:E)] hi hm).congr fun j => ?_)
  have he : (fun i : Fin 2 => (P.source (![(x:E),(y:E)] i)).X j) =
      fun i : Fin 2 => (Y (![ρ x,ρ y] i)).X j := by
    funext i
    fin_cases i
    · exact congrFun (hρ x).symm j
    · exact congrFun (hρ y).symm j
  rw [PointSource.reading, PointSource.reading, he]

theorem Represents.pair (h : Represents H τ ρ v x x')
    (R : Readings P) (hH : PointSource.Joint ν Y H)
    (hρ : ∀ x, (Y (ρ x)).X = (P.quotient.source x).X)
    {u : Space} (hu : u ≠ 0) (hg : Isolates ![0,point u] 0 g) (y : P.carrier) :
    charge H τ ![ρ x,ρ y] ![0,point u] v.field g = R.G u x' y := by
  have h₀ := (map_ne_zero_iff point point.injective).mpr hu
  have hi : Function.Injective (withCenter (![point u] : Config 2 1)) := by
    rw [withCenter, cons_one]
    exact Matrix.injective_pair_iff_ne.mpr h₀.symm
  have he := h ![ρ y] hi g hg.smooth hg.compact hg.here
    (fun i => by fin_cases i; exact hg.there 1 (by decide))
  rw [withCenter, cons_one, cons_one, cons_one] at he
  exact he.trans (pairing_eq R hH hρ hu x' y)

theorem Adjoins.acts {A : Action P.carrier} (h : Adjoins H τ ρ A)
    (R : Readings P) (hH : PointSource.Joint ν Y H)
    (hρ : ∀ x, (Y (ρ x)).X = (P.quotient.source x).X) : Acts H τ ρ A R.G := by
  intro u hu x y v g hg
  exact Represents.pair (show Represents H τ ρ v x (v.act A x) from h v x) R hH hρ hu hg y

private theorem middle_linear (R : Readings P) (hH : PointSource.Joint ν Y H)
    (hρ : ∀ x, (Y (ρ x)).X = (P.quotient.source x).X)
    (r : ι) (y : P.carrier) {u : Config 2 3} (hu : Function.Injective u) :
    ∃ F : P.carrier →ₗ[ℝ] ℝ, ∀ x, F x = H 3 ![r,ρ x,ρ y] u := by
  let ξ := fun j => Stencil.site (mesh (n j)) ∘ u
  have hx : Tendsto (fun j => position (mesh (n j)) ∘ ξ j) atTop (𝓝 u) :=
    Compact.representatives (mesh_vanishing.comp R.growing) u
  have ht (x : P.carrier) := Cubic.converges (i := r) hH rfl (hρ x) (hρ y) hu hx
  refine ⟨{ toFun := fun x => H 3 ![r,ρ x,ρ y] u
            map_add' := ?_
            map_smul' := ?_ }, fun _ => rfl⟩
  · intro a b
    refine tendsto_nhds_unique (ht (a+b)) (((ht a).add (ht b)).congr fun j => ?_)
    have hi (x : P.carrier) := (Cubic.bounded (Y r) (P.quotient.source x)
      (P.quotient.source y) j (ξ j)).integrable ν
    simp only [Cubic.triple, P.quotient.add, Pi.add_apply, mul_add, add_mul]
    exact (integral_add (hi a) (hi b)).symm
  intro c a
  rw [RingHom.id_apply, smul_eq_mul]
  refine tendsto_nhds_unique (ht (c • a)) (((ht a).const_mul c).congr fun j => ?_)
  simp only [Cubic.triple, P.quotient.smul, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun σ => by ring)

private theorem charge_linear (R : Readings P) (hH : PointSource.Joint ν Y H)
    (hρ : ∀ x, (Y (ρ x)).X = (P.quotient.source x).X)
    (τ : Fin 3 × Fin 3 → ι) (y : P.carrier) {p : Point 2}
    (hp : Function.Injective (![0,p] : Config 2 2)) (hg : Isolates ![0,p] 0 g)
    (hV : ContDiff ℝ ∞ V) :
    ∃ F : P.carrier →ₗ[ℝ] ℝ, ∀ x, F x = charge H τ ![ρ x,ρ y] ![0,p] V g := by
  let q (x : P.carrier) (t : Point 2) := T H τ ![ρ x,ρ y] ![0,p] (weight V g t) t
  have hi (x : P.carrier) : Integrable (q x) :=
    integrable hH hp hV hg.smooth hg.compact hg.flat
  have hq (t : Point 2) : ∃ F : P.carrier →ₗ[ℝ] ℝ, ∀ x, F x = q x t := by
    by_cases ht : t ∈ Set.range (![0,p] : Config 2 2)
    · obtain ⟨i,rfl⟩ := ht
      obtain ⟨_,he⟩ := hg.flat i
      refine ⟨0, fun x => ?_⟩
      unfold q
      rw [weight_zero V he, T_zero, LinearMap.zero_apply]
    have hu : Function.Injective (![t,0,p] : Config 2 3) := by
      rw [← cons_two]
      exact Fin.cons_injective_iff.mpr ⟨ht,hp⟩
    choose F hF using fun r => middle_linear R hH hρ r y hu
    refine ⟨∑ a, ∑ b, (weight V g t a b / 2) • F (τ (a,b)), fun x => ?_⟩
    simp only [q, T, cons_two, LinearMap.sum_apply, LinearMap.smul_apply, hF, smul_eq_mul]
  refine ⟨{ toFun := fun x => ∫ t, q x t
            map_add' := ?_
            map_smul' := ?_ }, fun _ => rfl⟩
  · intro a b
    rw [← integral_add (hi a) (hi b)]
    refine integral_congr_ae (.of_forall fun t => ?_)
    obtain ⟨_,he⟩ := hq t
    dsimp only
    rw [← he, ← he, ← he, map_add]
  intro c a
  rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  obtain ⟨_,he⟩ := hq t
  dsimp only
  rw [← he, ← he, map_smul, smul_eq_mul]

private theorem pairing_separates (R : Readings P) (S : Symmetry P) (x : P.carrier)
    (h : ∀ y, R.G (basis 2) x y = 0) : x = 0 := by
  have hp := R.plane S 2 one_pos x x
  rw [one_smul, S.orient_last] at hp
  exact (P.quotient_positive R.twist R.growing 1 one_pos).zero
    (hp.symm.trans (h (S.J (basis 2) x)))

theorem linear_detector (R : Readings P) (hH : PointSource.Joint ν Y H)
    (hρ : ∀ x, (Y (ρ x)).X = (P.quotient.source x).X)
    (τ : Fin 3 × Fin 3 → ι) (y : P.carrier) :
    ∃ L : (Point 2 → Point 2) →ₗ[ℝ] P.carrier →ₗ[ℝ] ℝ,
      ∀ v x x', Represents H τ ρ v x x' → R.G (basis 2) x' y = L v.field x := by
  have hu : basis 2 ≠ 0 := norm_ne_zero_iff.mp ((Tier.basis_unit 2).trans_ne one_ne_zero)
  have hi : Function.Injective (![0,point (basis 2)] : Config 2 2) :=
    Matrix.injective_pair_iff_ne.mpr ((map_ne_zero_iff point point.injective).mpr hu).symm
  obtain ⟨r,hg⟩ := (isolated_small hi 0).exists
  choose U hU using fun V : fields => charge_linear R hH hρ τ y hi hg
    (show ContDiff ℝ ∞ V.val from V.property)
  let L : fields →ₗ[ℝ] P.carrier →ₗ[ℝ] ℝ := {
    toFun := U
    map_add' A B := by
      refine LinearMap.ext fun x => ?_
      rw [LinearMap.add_apply, hU, hU, hU]
      exact velocity_add hH hi (show ContDiff ℝ ∞ A.val from A.property)
        (show ContDiff ℝ ∞ B.val from B.property) hg.smooth hg.compact hg.flat
    map_smul' c A := by
      refine LinearMap.ext fun x => ?_
      rw [RingHom.id_apply, LinearMap.smul_apply, hU, hU]
      exact velocity_smul (V := A.val) c }
  obtain ⟨U',hU'⟩ := fields.exists_isCompl
  refine ⟨L.comp (fields.projectionOnto U' hU'), fun w a b hb => ?_⟩
  rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left hU'
    (show w.field ∈ fields from w.smooth)]
  exact (hb.pair R hH hρ hu hg y).symm.trans (hU ⟨w.field,w.smooth⟩ a).symm

theorem Represents.unique {x'' : P.carrier} (h : Represents H τ ρ v x x')
    (h' : Represents H τ ρ v x x'') (R : Readings P) (S : Symmetry P)
    (hH : PointSource.Joint ν Y H) (hρ : ∀ x, (Y (ρ x)).X = (P.quotient.source x).X) :
    x' = x'' := by
  refine sub_eq_zero.mp (pairing_separates R S _ fun y => ?_)
  obtain ⟨L,hL⟩ := linear_detector R hH hρ τ y
  rw [map_sub, LinearMap.sub_apply, hL v x x' h, hL v x x'' h', sub_self]

/-- Once all individual labels have representatives, the original
two-point reading provides a common linear action on the quotient. -/
theorem action_of_readings (R : Readings P) (S : Symmetry P)
    (hH : PointSource.Joint ν Y H) (hρ : ∀ x, (Y (ρ x)).X = (P.quotient.source x).X)
    (h : ∀ v x, ∃ x', Represents H τ ρ v x x') :
    ∃ A : Action P.carrier, Adjoins H τ ρ A :=
  action_of_represents h (R.G (basis 2)) (pairing_separates R S) (linear_detector R hH hρ τ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
