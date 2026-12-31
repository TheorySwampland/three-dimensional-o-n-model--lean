module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Charge.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Charge.Jet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Combine constant and linear vector fields on a common sufficiently small shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe

open Filter MeasureTheory Metric
open Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point Config)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux
local notation "eAxis" => QFTInfra.CFT.axis (d := 2)
local notation "axialJet" => Thermal.Exclusion.Delete.Exterior.Shell.velocity 1
open scoped Topology ContDiff

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ}

variable (K : Column g) (hx : Scalar u t X) (v : Fin m → Symbol) (z : Config 2 m)

structure Work (V : Point 2 → Point 2) (c : ℝ) : Prop where
  continuous : Continuous V
  holds : ∀ᶠ r : ℝ in 𝓝[>] 0, charge (field K hx (Fin.cons none v) (Fin.cons 0 z))
    V (enlarge r) = c

variable {K hx v z} {V W : Point 2 → Point 2} {a b : ℝ}

theorem Work.add (h : Work K hx v z V a) (h' : Work K hx v z W b)
    (hz : Function.Injective (Fin.cons 0 z)) : Work K hx v z (V+W) (a+b) := by
  refine ⟨h.continuous.add h'.continuous,?_⟩
  filter_upwards [small_window hz,h.holds,h'.holds] with r hw ha hb
  rw [hw.add K hx v hz h.continuous h'.continuous,ha,hb]

theorem Work.smul (h : Work K hx v z V a) (c : ℝ) : Work K hx v z (c • V) (c*a) := by
  refine ⟨continuous_const.smul h.continuous,?_⟩
  filter_upwards [h.holds] with r ha
  exact (charge_smul _ V _ c).trans (congrArg (c * ·) ha)

theorem vector (K : Column g) (hx : Scalar u t X) (A : Table u ν t X) (v : Fin m → Symbol)
    (z : Config 2 m) (hz : Function.Injective (Fin.cons 0 z))
    (htime : Time K hx A v) (hzero : AwayZero K hx v z) (x : Point 2) :
    Work K hx v z (fun _ => x) (fderiv ℝ (scalarValue A v z) 0 x) := by
  have h (i : Fin 3) : Work K hx v z (fun _ => eAxis i)
      (fderiv ℝ (scalarValue A v z) 0 (eAxis i)) :=
    ⟨continuous_const,time K hx A v z hz htime hzero i⟩
  have hs := (((h 0).smul (x 0)).add ((h 1).smul (x 1)) hz).add ((h 2).smul (x 2)) hz
  have he : x 0 • eAxis 0 + x 1 • eAxis 1 + x 2 • eAxis 2 = x := by
    funext i
    fin_cases i <;> simp [QFTInfra.CFT.axis]
  have hv : (fun _ : Point 2 => x) =
      x 0 • (fun _ => eAxis 0) + x 1 • (fun _ => eAxis 1) + x 2 • (fun _ => eAxis 2) :=
    funext fun _ => he.symm
  have hd := congrArg (fderiv ℝ (scalarValue A v z) 0) he
  simp only [map_add,map_smul,smul_eq_mul] at hd
  rw [hv,← hd]
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
end

/-! Translated dilation and special Ward identities for one isolated scalar among arbitrary spectator marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe

open Filter MeasureTheory Metric
open Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point Config)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux
local notation "eAxis" => QFTInfra.CFT.axis (d := 2)
local notation "axialJet" => Thermal.Exclusion.Delete.Exterior.Shell.velocity 1
open scoped Topology ContDiff

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ}

variable (K : Column g) (hx : Scalar u t X) (A : Table u ν t X) (v : Fin m → Symbol)
    (z : Config 2 m) (hz : Function.Injective (Fin.cons 0 z))
    (htime : Time K hx A v) (hzero : AwayZero K hx v z)
    (hD : ∀ᶠ r : ℝ in 𝓝[>] 0, charge (field K hx (Fin.cons none v) (Fin.cons 0 z))
      id (enlarge r) = 3 * scalarValue A v z 0)

include hz htime hzero hD

theorem dilate (x : Point 2) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, charge (field K hx (Fin.cons none v) (Fin.cons 0 z))
      (fun y => y+x) (enlarge r) =
        fderiv ℝ (scalarValue A v z) 0 x + 3 * scalarValue A v z 0 := by
  have hd : Work K hx v z id (3 * scalarValue A v z 0) := ⟨continuous_id,hD⟩
  rw [show (fun y => y+x) = (fun _ => x) + (id : Point 2 → Point 2) from
    funext fun y => add_comm y x]
  exact ((vector K hx A v z hz htime hzero x).add hd hz).holds

theorem special
    (hM : ∀ i : Fin 3, i ≠ 2 → ∀ᶠ r : ℝ in 𝓝[>] 0,
      charge (field K hx (Fin.cons none v) (Fin.cons 0 z)) (angular 2 i) (enlarge r) = 0)
    (hK : ∀ᶠ r : ℝ in 𝓝[>] 0,
      charge (field K hx (Fin.cons none v) (Fin.cons 0 z)) axialJet (enlarge r) = 0)
    (x : Point 2) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, charge (field K hx (Fin.cons none v) (Fin.cons 0 z))
      (fun y => axialJet (y+x)) (enlarge r) =
        fderiv ℝ (scalarValue A v z) 0 (axialJet x) + 3 * (2*x 2) * scalarValue A v z 0 := by
  have hd : Work K hx v z id (3 * scalarValue A v z 0) := ⟨continuous_id,hD⟩
  have hk : Work K hx v z axialJet 0 :=
    ⟨(Thermal.Exclusion.Delete.Exterior.Shell.Flow.velocity_smooth 1).continuous,hK⟩
  have hm (i : Fin 3) (hi : (2 : Fin 3) ≠ i) : Work K hx v z (angular 2 i) 0 :=
    ⟨angular_continuous _ _,hM i hi.symm⟩
  have h := (vector K hx A v z hz htime hzero (axialJet x)).add (hd.smul (2*x 2)) hz
  have h' := (h.add ((hm 0 (by decide)).smul (2*x 0)) hz).add ((hm 1 (by decide)).smul (2*x 1)) hz
  have he := (h'.add hk hz).holds
  rw [expand_jet]
  simpa only [mul_zero,add_zero,show 2*x 2*(3*scalarValue A v z 0) =
    3*(2*x 2)*scalarValue A v z 0 by ring] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
