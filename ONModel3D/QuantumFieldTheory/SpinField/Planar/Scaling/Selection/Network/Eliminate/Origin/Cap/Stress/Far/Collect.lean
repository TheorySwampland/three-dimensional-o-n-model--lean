module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Mean
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Combine the input and every fixed spectator in one box. Its physical
size and the prediction bound are independent of the template width. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Far

open QFTInfra.Foundation Critical Filter MeasureTheory NonGaussian
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Planar.Stress.Fixed (Observable prediction prediction_nonneg)
open Thermal.Exclusion.Delete.Exterior.Motion (Front WallCost)
open Selection.Letter.Packet.Field.Radial
open Mobius Mobius.Table
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ R₀ A P : ℝ} {s : System Q Δ}
    {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable}
    {U : Ultrafilter ℕ} {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

private theorem front_price {r l : ℕ} {C : ℝ} {Y : Observable}
    (w : Front n r Y) (hC : 0 < C) (hc : WallCost C) (hl : 0 < l) (hw : w.inside l)
    (hy : prediction Y r ≤ P) (ha : ∀ j : Fin n, prediction (w.read j.succ) (w.radius j.succ) ≤ A) :
    prediction w.total l ≤ C^(n+1) * (P * A^n) := by
  have h := Planar.Stress.Fixed.Gap.Infinity.product_price w.apart
    (fun i => by have := w.steps i; omega) hl hw hC (fun i => hc _ (w.steps i)) w.finite w.localize
  rw [Fin.prod_univ_succ,w.near,w.size] at h
  have hP := (prediction_nonneg _ _).trans hy
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul hy ?_
    (Finset.prod_nonneg fun _ _ => prediction_nonneg _ _) hP) (pow_nonneg hC.le _))
  rw [← Fin.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg _ _) fun j _ => ha j

theorem collect (S : Scene hν s T W κ M δ m X U K Λ) (hX : Input m X P)
    (η : Fin n → Mark) {z : Config 2 n} (hz : Free₀ R₀ z) :
    ∃ H D : ℝ, ∃ hH : 0 < H, 0 ≤ D ∧ ∀ᶠ e : ℝ in 𝓝[>] 0,
      array Δ W (fun _ => e) η z ∈ Clean (beyond R₀) ∧
      Input (m.shift 0 H hH.le) (fun k => X k * m.read hν (array Δ W (fun _ => e) η z) k) D := by
  obtain ⟨ρ,hρ,hsep,hfar⟩ := exists_apart hz.1 hz.2
  obtain ⟨B,hB,hseed⟩ := seed_price S.raw S.probe S.cluster S.templates hρ
  obtain ⟨C,hC,hc⟩ := Planar.Stress.Fixed.Construction.WallGate.cost_inner Current.bounded_twist
  have hP : 0 ≤ P := by
    obtain ⟨k,hk⟩ := hX.price.exists
    exact (prediction_nonneg _ _).trans hk
  let H := 4*R₀ + ‖z‖ + 4*ρ + 1
  have hR := S.size
  have hH : 0 < H := by unfold H; positivity
  have hfit (j) : ‖z j‖ + 4*ρ < H := by
    unfold H
    linarith only [norm_le_pi_norm z j,hR]
  let l := m.shift 0 H hH.le
  refine ⟨H,C^(n+1) * (P * (B+1)^n),hH,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hρ)] with e he
  let Z (j : Fin n) := seed Δ W e (η j)
  have hZ (j) := hseed e he.1 (by linarith only [he.2]) (η j)
  have ha : Apart R₀ z (fun _ => ρ) Z :=
    ⟨fun _ => hρ,fun j => (hZ j).1,hsep,hfar⟩
  have hload := Window.load_at hν S.size hX l.radius l.scale
    (by unfold H; linarith only [norm_nonneg z,hρ]) ha hfit
    (P := fun _ => B) (B := fun _ => B+1) (fun j => (hZ j).2) (fun _ => lt_add_one _)
  refine ⟨ha.member,?_,?_,?_⟩
  · filter_upwards [hload] with k hk
    obtain ⟨w,_,_,hw⟩ := hk
    rw [array,← hw]
    exact w.bounded
  · filter_upwards [hload] with k hk
    obtain ⟨w,hw,_,heq⟩ := hk
    rw [array,← heq]
    exact w.support hw
  · filter_upwards [hload,hX.price,l.positive hH] with k hk hp hl
    obtain ⟨w,hw,hb,heq⟩ := hk
    rw [array,← heq]
    exact front_price w hC hc hl hw hp hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Far
end
