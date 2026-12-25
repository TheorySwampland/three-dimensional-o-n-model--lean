module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Label
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.PhasePair
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Graph

/-! The tables of a finite torus as mixtures of XY moments over the
coordinates transverse to the plane, large-charge/orderhit.md. At a fixed
transverse configuration the phases form a ferromagnetic XY model, and a
label at `x` carries the radius left at `x`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain

open Filter MeasureTheory
open scoped Topology ComplexConjugate
open QuantumFieldTheory.SpinField.Critical.Charge
open QuantumFieldTheory.SpinField.Critical.Charge.Needle
open QuantumFieldTheory.SpinField.NonGaussian

variable {N : ℕ+} {i j : Fin N}

theorem continuous_labels (i j : Fin N) (P M : Multiset Site) : Continuous (labels i j P M) := by
  have hc (x : Site) : Continuous fun σ : SpinConfiguration N => coord i j (σ x) :=
    (continuous_coord i j).comp (continuous_apply x)
  exact (continuous_multiset_prod P fun x _ => hc x).mul
    (continuous_multiset_prod M fun x _ => Complex.continuous_conj.comp (hc x))

theorem table_eq (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (P M : Multiset Site) :
    table i j ν P M = ∫ σ, (labels i j P M σ).re ∂ν.toMeasure :=
  (integral_re ((continuous_labels i j P M).integrable_of_hasCompactSupport
    (.of_compactSpace _))).symm

theorem tendsto_table {ι : Type*} {l : Filter ι} {u : ι → ProbabilityMeasure (SpinConfiguration N)}
    {ν : ProbabilityMeasure (SpinConfiguration N)} (h : Tendsto u l (𝓝 ν)) (i j : Fin N)
    (P M : Multiset Site) : Tendsto (fun k => table i j (u k) P M) l (𝓝 (table i j ν P M)) := by
  simp only [table_eq]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (BoundedContinuousFunction.mkOfCompact ⟨fun σ => (labels i j P M σ).re,
      Complex.continuous_re.comp (continuous_labels i j P M)⟩)

variable {T : Type} [AddCommGroup T] {β : ℝ}

/-- The XY model of the phases at a fixed transverse configuration. -/
def graph (hβ : 0 ≤ β) (π : Site →+ T) (u : T → Disc i j) : Bridge.Graph T (T × Fin 3) where
  left e := e.1
  right := Needle.target π
  coupling := phaseCoupling β π u
  nonneg := phaseCoupling_nonneg hβ π u

/-- The product of the radii at the labels of a table. -/
def radii (π : Site →+ T) (u : T → Disc i j) (P : Multiset Site) : ℝ :=
  (P.map fun x => discRadius (u (π x))).prod

/-- The character of the labels of a table. -/
def character (π : Site →+ T) (P : Multiset Site) : XY.Charge T :=
  (P.map fun x => XY.evaluation (π x)).prod

theorem radii_nonneg (π : Site →+ T) (u : T → Disc i j) (P : Multiset Site) : 0 ≤ radii π u P :=
  Multiset.prod_nonneg fun a ha => by
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp ha
    exact discRadius_nonneg _

theorem continuous_radii (i j : Fin N) (π : Site →+ T) (P : Multiset Site) :
    Continuous fun u : T → Disc i j => radii π u P :=
  continuous_multiset_prod P fun x _ => (continuous_discRadius i j).comp (continuous_apply (π x))

theorem character_apply (π : Site →+ T) (P : Multiset Site) (z : T → Circle) :
    (character π P z : ℂ) = (P.map fun x => (z (π x) : ℂ)).prod := by
  induction P using Multiset.induction_on with
  | empty => simp [character]
  | cons x P ih =>
    rw [character,Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,← ih]
    rfl

theorem labels_joined (h : i ≠ j) (π : Site →+ T) (P M : Multiset Site)
    (u : T → Disc i j) (z : T → Circle) :
    (labels i j P M (extendPeriod π (joined T h (u,z)))).re =
      radii π u P * radii π u M * XY.re ((character π P / character π M) z) := by
  have hp : (P.map fun x => coord i j (extendPeriod π (joined T h (u,z)) x)).prod =
      (radii π u P : ℂ) * (character π P z : ℂ) := by
    rw [character_apply,radii,← Complex.ofRealHom_eq_coe,map_multiset_prod,Multiset.map_map,
      ← Multiset.prod_map_mul]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => coord_joinSpin h _ _)
  have hm : (M.map fun x => conj (coord i j (extendPeriod π (joined T h (u,z)) x))).prod =
      (radii π u M : ℂ) * conj (character π M z : ℂ) := by
    rw [character_apply,radii,← Complex.ofRealHom_eq_coe,map_multiset_prod,Multiset.map_map,
      map_multiset_prod,Multiset.map_map,← Multiset.prod_map_mul]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => ?_)
    change conj (coord i j (joinSpin h (u (π x),z (π x)))) = _
    rw [coord_joinSpin,map_mul,Complex.conj_ofReal]
    rfl
  rw [labels,hp,hm,mul_mul_mul_comm,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  change _ = _ * XY.re (character π P z / character π M z)
  rw [XY.re,div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj]

variable [Fintype T]

/-- The law of the transverse configuration, relative to the uniform one. -/
def density (β : ℝ) (π : Site →+ T) (u : T → Disc i j) : ℝ :=
  Real.exp (β * transverseEnergy π u) *
    XY.partition (phaseEdge π) (phaseCoupling β π u) 1 / torusPartition N β π

theorem density_nonneg (β : ℝ) (π : Site →+ T) (u : T → Disc i j) : 0 ≤ density β π u :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (XY.partition_pos _ _ _).le) (torusPartition_pos _ _ _).le

/-- A table of the torus is the average of the XY moment of its character. -/
theorem table_torus (h : i ≠ j) (β : ℝ) (π : Site →+ T) (P M : Multiset Site) :
    table i j (torusState N β π) P M = ∫ u, density β π u * (radii π u P * radii π u M) *
      XY.fourier (phaseEdge π) (phaseCoupling β π u) (character π P / character π M)
        ∂discProduct i j T := by
  have hc : Continuous fun σ : SpinConfiguration N => (labels i j P M σ).re :=
    Complex.continuous_re.comp (continuous_labels i j P M)
  rw [table_eq,torusState,integral_periodLaw π _ hc,integral_torusLaw,integral_joined T h
    (F := fun η => (labels i j P M (extendPeriod π η)).re * torusWeight β π η)
    ((hc.comp (continuous_extendPeriod N π)).mul (continuous_torusWeight N β π)),← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have he (z : T → Circle) :
      (labels i j P M (extendPeriod π (joined T h (u,z)))).re * torusWeight β π (joined T h (u,z)) =
        radii π u P * radii π u M * Real.exp (β * transverseEnergy π u) *
          (XY.re ((character π P / character π M) z) *
            XY.angleWeight (phaseEdge π) (phaseCoupling β π u) 1 z) := by
    rw [labels_joined,weight_joined]
    ring
  simp only [he]
  rw [integral_const_mul]
  change _ * XY.coefficient (phaseEdge π) (phaseCoupling β π u) _ / _ = _
  have hz := (XY.partition_pos (phaseEdge π) (phaseCoupling β π u) 1).ne'
  rw [density,XY.fourier]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain
end
