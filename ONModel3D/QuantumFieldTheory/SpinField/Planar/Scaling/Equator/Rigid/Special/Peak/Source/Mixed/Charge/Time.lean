module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Charge.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Rotate.Result

/-! The time component of a permuted configuration measures the corresponding original spatial component. -/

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

variable (K : Column g) (hx : Scalar u t X) (v : Fin m → Symbol)
    {z : Config 2 m} {y : Point 2}

theorem coordinates_cons (p : Equiv.Perm (Fin 3)) (y : Point 2) (z : Config 2 m) :
    coordinates p ∘ Fin.cons y z = Fin.cons (coordinates p y) (coordinates p ∘ z) := by
  funext i
  cases i using Fin.cases <;> simp

theorem coordinates_injective (p : Equiv.Perm (Fin 3)) (hz : Function.Injective (Fin.cons 0 z)) :
    Function.Injective (Fin.cons 0 (coordinates p ∘ z)) := by
  have h := (coordinates p).injective.comp hz
  rwa [coordinates_cons,map_zero] at h

theorem density_coordinates (hz : Function.Injective (Fin.cons 0 z))
    (p : Equiv.Perm (Fin 3)) {χ : Point 2 → ℝ} (hχ : Window (coordinates p ∘ z) χ)
    (y : Point 2) :
    density (field K hx (Fin.cons none v) (Fin.cons 0 z))
      (fun _ => eAxis (p 2)) (χ ∘ coordinates p) y =
    density (field K hx (Fin.cons none v) (Fin.cons 0 (coordinates p ∘ z)))
      (fun _ => eAxis 2) χ (coordinates p y) := by
  unfold density
  refine (Equiv.sum_comp p _).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => (Equiv.sum_comp p _).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [axis_slope p i hχ.smooth]
  by_cases h : coordinates p y ∈ tsupport (fderiv ℝ χ)
  · have hi := hχ.slope (coordinates_injective p hz) h
    have hi' : Function.Injective (Fin.cons y (Fin.cons 0 z)) := by
      have ht : Function.Injective (coordinates p ∘ Fin.cons y (Fin.cons 0 z)) := by
        rwa [coordinates_cons,coordinates_cons,map_zero]
      exact fun _ _ he => ht (congrArg (coordinates p) he)
    have he := rotate K hx (Fin.cons none v) (Fin.cons 0 z) y hi' p i j
    change field K hx (Fin.cons none v) (coordinates p ∘ Fin.cons 0 z)
      (coordinates p y) i j = _ at he
    rw [coordinates_cons,map_zero] at he
    rw [he]
    have ha : eAxis (p 2) (p j) = eAxis 2 j := congrFun (axis_coordinates p 2) j
    simp only [ha]
  · simp only [image_eq_zero_of_notMem_tsupport h,_root_.zero_apply,
      zero_mul]

theorem charge_coordinates (hz : Function.Injective (Fin.cons 0 z))
    (p : Equiv.Perm (Fin 3)) {χ : Point 2 → ℝ} (hχ : Window (coordinates p ∘ z) χ) :
    charge (field K hx (Fin.cons none v) (Fin.cons 0 z))
      (fun _ => eAxis (p 2)) (χ ∘ coordinates p) =
    charge (field K hx (Fin.cons none v) (Fin.cons 0 (coordinates p ∘ z)))
      (fun _ => eAxis 2) χ := by
  rw [charge,charge,← integral_coordinates p (density _ (fun _ => eAxis 2) χ)]
  exact integral_congr_ae (.of_forall (density_coordinates K hx v hz p hχ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
end

/-! Relate derivatives at the origin before and after relabeling the axes. -/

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

def scalarValue (A : Table u ν t X) (v : Fin m → Symbol) (z : Config 2 m) (w : Point 2) :=
  A.H (m+1) (Fin.cons none v) (Fin.cons w z)

theorem value_diff (A : Table u ν t X) (v : Fin m → Symbol)
    {z : Config 2 m} (hz : Function.Injective (Fin.cons 0 z)) :
    DifferentiableAt ℝ (scalarValue A v z) 0 :=
  ((A.read (Fin.cons none v)).analytic hz).differentiableAt.comp 0 (cons_diff z 0)

theorem value_direction (ht : Tendsto t u atTop) (hν : IsFreeBoundaryState betaChi ν)
    (hx : Scalar u t X) (A : Table u ν t X) (v : Fin m → Symbol)
    {z : Config 2 m} (hz : Function.Injective (Fin.cons 0 z)) (p : Equiv.Perm (Fin 3)) :
    fderiv ℝ (scalarValue A v (coordinates p ∘ z)) 0 (eAxis 2) =
      fderiv ℝ (scalarValue A v z) 0 (eAxis (p 2)) := by
  let f := scalarValue A v (coordinates p ∘ z)
  have he : f ∘ coordinates p =ᶠ[𝓝 0] scalarValue A v z := by
    have hw : ∀ᶠ w in 𝓝 (0 : Point 2), ∀ i, w ≠ z i := by
      refine eventually_all.mpr fun i => continuousAt_id.eventually_ne ?_
      exact fun h => (Fin.cons_injective_iff.mp hz).1 ⟨i,h.symm⟩
    filter_upwards [hw] with w hw'
    have hi : Function.Injective (Fin.cons w z) :=
      Fin.cons_injective_iff.mpr ⟨fun ⟨i,h⟩ => hw' i h.symm,(Fin.cons_injective_iff.mp hz).2⟩
    have hf : cube p (fun _ => true) = coordinates p := by
      funext x i
      change (Stress.direction true : ℝ) * x (p i) = x (p i)
      simp [Stress.direction]
    have h := A.cubic ht hν hx (Fin.cons none v) hi p (fun _ => true)
    rw [hf,coordinates_cons] at h
    exact h
  have hd : DifferentiableAt ℝ f (coordinates p 0) := by
    rw [map_zero]
    exact value_diff A v (coordinates_injective p hz)
  rw [← he.fderiv_eq, (hd.hasFDerivAt.comp 0 (coordinates p).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]
  change _ = fderiv ℝ f (coordinates p 0) (coordinates p (eAxis (p 2)))
  rw [axis_coordinates,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
end

/-! From a single temporal derivative obtain the Ward identity in all three directions. -/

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

def Time : Prop :=
  ∀ z : Config 2 m, Function.Injective (Fin.cons 0 z) →
    ∀ᶠ r : ℝ in 𝓝[>] 0, charge (field K hx (Fin.cons none v) (Fin.cons 0 z))
      (fun _ => eAxis 2) (enlarge r) = fderiv ℝ (scalarValue A v z) 0 (eAxis 2)

def AwayZero (z : Config 2 m) : Prop :=
  ∀ (i : Fin 3) (χ : Point 2 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
    (∀ j, Fin.cons (α := fun _ : Fin (m+1) => Point 2) 0 z j ∉ tsupport χ) →
      charge (field K hx (Fin.cons none v) (Fin.cons 0 z)) (fun _ => eAxis i) χ = 0

theorem time (z : Config 2 m) (hz : Function.Injective (Fin.cons 0 z))
    (htime : Time K hx A v) (hzero : AwayZero K hx v z) (i : Fin 3) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, charge (field K hx (Fin.cons none v) (Fin.cons 0 z))
      (fun _ => eAxis i) (enlarge r) = fderiv ℝ (scalarValue A v z) 0 (eAxis i) := by
  let p := Equiv.swap (2 : Fin 3) i
  have hz' := coordinates_injective p hz
  filter_upwards [small_window hz,small_window hz',htime _ hz'] with r hw hw' ht
  have he := Window.pull p hw'
  have h := hzero (p 2) (enlarge r - enlarge r ∘ coordinates p) (hw.smooth.sub he.smooth) (hw.compact.sub he.compact)
    (hw.difference he)
  rw [hw.sub K hx v hz he (continuous_const (y := eAxis (p 2))),sub_eq_zero,
    charge_coordinates K hx v hz p hw',ht,value_direction g.tends hν hx A v hz p] at h
  simpa only [p,Equiv.swap_apply_left] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
