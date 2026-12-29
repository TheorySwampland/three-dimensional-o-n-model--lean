module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Dyadic.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Dyadic.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Dyadic.Limit

/-! Ordinary exterior prediction and summable errors of dilation
suffice to take a radial limit. No convergence in the ordinary
local L² space is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Dyadic

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress.Shear.Net (localSpace)
open Stress.Shear.Net.Window (Atom placed reflected placed_total reflected_isometry)
open Stress.Shear.Net.Packet (inclusion inclusion_dense linear linear_apply)
open Infrared.Moving (Chart word word_inside placed_word)
open Planar.Recovery.Layer.Match.Sphere (unit)
open scoped InnerProductSpace

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Filter
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (Exterior raw)
open Stress.Shear.Positive (Magnetic)
open Stress.Insertion.Radial (flow_contract flow_symm UnitRadius)
open FirstZero.Ball (integrate)
open scoped Topology

def difference (h : Chart μ K Δ) (P : ℕ → Interior μ) : ℕ → Interior μ
  | 0 => P 0
  | n+1 => P (n+1) - (8:ℝ) • shrink h (P n)

def SummableErrors (h : Chart μ K Δ) (P : ℕ → Interior μ) : Prop :=
  Summable (fun n => (8:ℝ)^n * ‖difference h P n‖)

theorem radial_bound (h : Chart μ K Δ) (P : ℕ → Interior μ) {C : ℝ}
    (he : SummableErrors h P) (hp : ∀ m, Predicts h (P m) C) :
    ∃ D : ℝ, ∀ n, ‖h.contract (P n)‖ ≤ D := by
  have hh : UnitRadius half.val := ⟨half.property,half_le⟩
  refine bounded (w := fun n => h.contract (P n))
    (u := fun n => h.contract (difference h P n)) (C := C)
    (flow_contract h.conformal h.bounded hh) (flow_symm h.conformal h.bounded hh)
    rfl ?_ (fun _ => h.norm_contract _) he (fun m k _ => (hp m).bound _)
  intro n
  rw [difference,map_sub,map_smul,contract_shrink,add_sub_cancel]

structure Measured (h : Chart μ K Δ) (A : ScalarEntries) : Prop where
  continuous : ∀ {n : ℕ} (l : Fin n → Fin 2), ContinuousOn (fun y => A n l y 0) (Sphere.exterior n)
  reading : ∃ (P : ℕ → Interior μ) (C : ℝ), SummableErrors h P ∧ (∀ n, Predicts h (P n) C) ∧
    ∀ (a : Block), Exterior a →
      Tendsto (fun n => ⟪(P n).val,raw h.regular.products a⟫_ℝ) atTop
        (𝓝 (integrate (fun y => (Real.sqrt 2)^a.n * A a.n a.l y 0) a.f))

theorem Measured.reads {h : Chart μ K Δ} {A : ScalarEntries} (d : Measured h A) :
    ∃ v : Magnetic K Δ, Sphere.Reads A v := by
  obtain ⟨P,_,he,hp,hr⟩ := d.reading
  obtain ⟨_,hb⟩ := radial_bound h P he hp
  exact reads_of_limit h P hb d.continuous hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Dyadic
end
