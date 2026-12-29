module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Transport

/-! Normalize every dual energy vector on the moving right frame.
The ordinary normalization is that of the physical radial columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference Module MvPowerSeries
open Reference.Action Reference.Action.Series
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Outer Setup)
open Letter.Center (reading)
open LocalTest (regular)
open scoped Classical

variable {ι σ : Type} [DecidableEq ι] [DecidableEq σ] [Fintype σ]
    {E : Type*} [AddCommGroup E] [Module ℝ E]

omit [DecidableEq σ] [Fintype σ] in
theorem reading_origin (D : Series ι (Dual ℝ E)) (x : Series ι E) :
    constantCoeff (reading D x) = term 0 D (term 0 x) := by
  simp only [reading,← coeff_zero_eq_constantCoeff_apply,value_coeff,Finsupp.antidiagonal_zero,
    Finset.sum_singleton]

theorem leading_row (D : σ → Series ι (Dual ℝ E))
    {B : Matrix σ σ (MvPowerSeries ι ℝ)} (hb : constantCoeff.mapMatrix B = 1)
    (i : σ) (x : Series ι E) :
    constantCoeff ((∑ k, B i k • reading (D k)) x) = term 0 (D i) (term 0 x) := by
  have h (k : σ) : constantCoeff (B i k) = if i = k then 1 else 0 :=
    (congrFun (congrFun hb i) k).trans Matrix.one_apply
  simp [LinearMap.sum_apply,LinearMap.smul_apply,h,ite_mul,reading_origin]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v}

structure Projection (z : Level s he d) where
  row : EnergyIndex v d → Series (Fin r) (regular v.fixed) →ₗ[MvPowerSeries (Fin r) ℝ]
    MvPowerSeries (Fin r) ℝ
  base : ∀ i x, constantCoeff (row i x) = energyReadings he (term 0 x) i
  exact_column : ∀ i j, row i (z.column j) = if i = j then 1 else 0
  motion : ∀ i x, row i (rescale s d x) = row i x + ∑ k, z.increment i k * row k x

theorem Level.prepare (z : Level s he d)
    (D : EnergyIndex v d → Series (Fin r) (Dual ℝ (regular v.fixed)))
    (H : Matrix (EnergyIndex v d) (EnergyIndex v d) (MvPowerSeries (Fin r) ℝ))
    (hD : ∀ i, term 0 (D i) = Letter.Packet.row (energyReadings (d := d) he) i)
    (hM : ∀ i x, reading (D i) (rescale s d x) =
      reading (D i) x + ∑ k, H i k * reading (D k) x) :
    Nonempty (Projection z) := by
  let F := fun i => reading (D i)
  have h : constantCoeff.mapMatrix (overlap F z.column) = 1 := by
    ext i j
    change constantCoeff (reading (D i) (z.column j)) = (1 : Matrix (EnergyIndex v d) (EnergyIndex v d) ℝ) i j
    rw [reading_origin,hD,Matrix.one_apply]
    have hn := congrArg constantCoeff (z.normal i j)
    rw [← coeff_zero_eq_constantCoeff_apply,evaluate_coeff] at hn
    simpa only [apply_ite constantCoeff,map_one,map_zero] using hn
  obtain ⟨B,hB,hB',hb⟩ := inverse_of_constant h
  obtain ⟨hcol,hm⟩ := align (D := F) (V := z.column) (L := z.increment) (H := H)
    (T := rescale s d) hB hB' z.motion hM
  refine ⟨⟨fun i => ∑ k, B i k • F k,?_,hcol,hm⟩⟩
  intro i x
  exact (leading_row D hb i x).trans (congrArg (fun g : Dual ℝ (regular v.fixed) =>
    g (term 0 x)) (hD i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
