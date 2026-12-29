module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Trace
public import UniqueCFT.Conformal.DistributionProduct
public import NonzeroQFT.AngularVolume
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Moment

/-! Separate the first two coordinates from the last two in Lebesgue
measure, and identify the compact tensor readings of the real field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Critical Filter MeasureTheory
open Critical.Interaction hiding radius
open QFTInfra.Foundation Collision
open FirstZero.Ball (RealWord Separate integrate)
open scoped Topology ComplexConjugate

variable {P : FieldLaw 2} {H A : Dipole} {K : Kernel 2} {M : MomentFamily 2} {Δ : ℝ}
    {n : ℕ} {l : Fin n → Fin 2} {f : Fin n → RealTest}

open QFTInfra.CFT Stress Stress.Geometry
open FirstZero.Ball (reading)

abbrev Plane := Config 2 2
abbrev Layout := Plane × Plane

def join : Layout ≃ᵐ Config 2 4 :=
  ((MeasurableEquiv.arrowCongr' (finSumFinEquiv (m := 2) (n := 2)).symm
    (MeasurableEquiv.refl (Point 2))).trans (MeasurableEquiv.sumPiEquivProdPi _)).symm

theorem join_apply (w : Layout) : join w = Fin.append w.1 w.2 := by
  funext k
  fin_cases k <;> rfl

theorem preserves : MeasurePreserving join volume volume := by
  exact ((volume_preserving_arrowCongr' (finSumFinEquiv (m := 2) (n := 2)).symm
      (MeasurableEquiv.refl (Point 2)) (MeasurePreserving.id volume)).trans
    (volume_measurePreserving_sumPiEquivProdPi (fun _ => Point 2))).symm

def density (A : Dipole) (u : Plane) := A.1 (u 0) * A.2 (u 1)

def mass (A H : Dipole) (w : Layout) := density A w.1 * density H w.2

theorem density_eq (A : Dipole) (u : Plane) :
    (∏ k, block A k (u k)) = density A u := by
  simp only [Fin.prod_univ_two,block,Matrix.cons_val_zero,Matrix.cons_val_one,density]

theorem mass_eq (A H : Dipole) (w : Layout) :
    (∏ k, rows A H k (join w k)) = mass A H w := by
  rw [Fin.prod_univ_add (a := 2) (b := 2),rows,join_apply]
  simp only [Fin.append_left,Fin.append_right,density_eq,mass]

variable (hm : RepresentsMoments (components P) M) (hk : RepresentsSeparated M K)
include hm hk

theorem tensor (l : Fin n → Fin 2) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hd : Separate f) :
    Integrable (fun z => K n l z * ∏ i, f i (z i)) ∧
      RealWord (components P) l f = integrate (K n l) f :=
  ⟨ConformalFieldTheory.Ward.integrable_product hk l hf hd,reading hm hk l _ hf hd⟩

theorem kernel_four (A H : Dipole) (i j : Fin 2)
    (hf : ∀ k, HasCompactSupport ⇑(rows A H k)) (hd : Separate (rows A H)) :
    Integrable (fun w : Layout => four K w.1 w.2 i j * mass A H w) ∧
    RealWord (components P) (label i j) (rows A H) =
      ∫ w : Layout, four K w.1 w.2 i j * mass A H w := by
  obtain ⟨hi,he⟩ := tensor hm hk (label i j) hf hd
  have hh (w : Layout) : K 4 (label i j) (join w) * (∏ k, rows A H k (join w k)) =
      four K w.1 w.2 i j * mass A H w := by
    rw [mass_eq,join_apply]
    rfl
  refine ⟨?_,?_⟩
  · exact ((preserves.integrable_comp hi.aestronglyMeasurable).mpr hi).congr
      (Eventually.of_forall hh)
  rw [he,integrate,← preserves.integral_comp']
  exact integral_congr_ae (Eventually.of_forall hh)

open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

theorem kernel_two (hu : UnitTwoPoint K Δ) (A : Dipole) (i : Fin 2)
    (hf : ∀ k, HasCompactSupport ⇑(block A k)) (hd : Separate (block A)) :
    Integrable (fun u : Plane => chord Δ u * density A u) ∧
    RealWord (components P) ![i,i] (block A) = ∫ u : Plane, chord Δ u * density A u := by
  obtain ⟨hi,he⟩ := tensor hm hk ![i,i] hf hd
  have hh : ∀ᵐ u : Plane, K 2 ![i,i] u * (∏ k, block A k (u k)) =
      chord Δ u * density A u := by
    filter_upwards [ae_injective_config 2] with u hi'
    have hp : (![u 0,u 1] : Plane) = u := by funext k; fin_cases k <;> rfl
    have hb := hu i i _ _ (hi'.ne (by decide : (0:Fin 2) ≠ 1))
    rw [hp,interaction_radius] at hb
    rw [density_eq,chord]
    exact congrArg (· * density A u) (hb.trans (ite_eq_left rfl))
  exact ⟨hi.congr hh,he.trans (integral_congr_ae hh)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
