module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Grid

/-! A column with the correct coordinates at its own energy
gives the correct readings in every larger radial band. Magnetic
labels satisfy the coordinate condition with no scale factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary

open Critical Reference Reference.Action Reference.Action.Series Meet.Reading Stress
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Eigen flow_symm UnitRadius band_mono)
open Stress.Fusion.Odd (Full)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Return.Local
open Smooth (Label)
open Band (EnergyIndex modeVector modeDegree modeFrame energyReadings cut)
open MvPowerSeries Finset
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ e d T : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {x y : space Q Δ} {P : Label s}

local notation "K" => normalizedKernel Q
local notation "G" => magneticExtension (normalizedKernel Q)
local notation "Y" => Stress.Fusion.Odd.Magnet.state (normalizedKernel Q) Δ

structure Represents (P : Label s) (x : space Q Δ) : Prop where
  eigen : Eigen G Δ P.energy x
  low : P.energy ≤ 3
  exact_read : ∀ i : EnergyIndex v 3 P.energy,
    energyReadings v 3 (letter P) i = ⟪x,modeVector v 3 i.val⟫

theorem fixed (P : Label s) : atEnergy P.energy v (letter P) = letter P := by
  simp only [expansion,map_sum,map_smul,P.frame.base]

theorem magnetic (V : Band.Spectrum s 3) (p : Short.Spin.Seed v)
    (hf : Full K Δ) (hd : Δ ≤ 3) (k : Fin 2) :
    Represents (Short.Spin.label V p k) (Y k) := by
  refine ⟨v.system.geometry.eigen k,hd,?_⟩
  let u := fun j => (V.dual Δ).row j (embed (p.test k))
  change ∀ i : EnergyIndex v 3 Δ, energyReadings v 3 (term 0 ((V.layer Δ).synth u)) i =
    Short.Spin.pairing v k i.val
  intro i
  rw [← (V.dual Δ).base i ((V.layer Δ).synth u),Band.Frame.synth_apply,map_sum]
  have he : (∑ j, u j • (V.dual Δ).row i ((V.layer Δ).column j)) = u i := by
    simp only [smul_eq_mul,(V.dual Δ).exact_column,mul_ite,mul_one,mul_zero,
      sum_ite_eq,mem_univ,ite_true]
  simp only [map_smul]
  rw [he]
  exact ((V.dual Δ).base i (embed (p.test k))).trans (by rw [initial]; exact p.real hf k i)

theorem orthogonal (u : Radial.System Q Δ) (hx : Eigen G Δ e x)
    (hy : Eigen G Δ d y) (hd : d ≠ e) : ⟪x,y⟫ = 0 := by
  have ht : UnitRadius (1/2) := by constructor <;> norm_num
  have h := flow_symm u.geometry.conformal u.geometry.bounded ht x y
  rw [hx _ ht,hy _ ht,real_inner_smul_left,real_inner_smul_right] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left fun he =>
    hd ((Real.rpow_right_inj ht.1 (by norm_num)).mp he.symm)

namespace Represents

variable (h : Represents P x)
include h

theorem read (hy : Eigen G Δ P.energy y) : Band.read v hy (letter P) = ⟪x,y⟫ := by
  let U := cut Q Δ 3
  let b := (modeFrame v 3).basis
  let Z : U := ⟨y,band_mono h.low hy.band⟩
  let c := b.repr Z
  have hp (u : space Q Δ) :
      ⟪u,y⟫ = ∑ i, c i * ⟪u,modeVector v 3 i⟫ := by
    have he : ∑ i, c i • modeVector v 3 i = y := by
      simpa only [map_sum,map_smul,Submodule.subtype_apply] using!
        congrArg U.subtype (b.sum_repr Z)
    conv_lhs => rw [← he,_root_.inner_sum]
    exact sum_congr rfl fun _ _ => real_inner_smul_right _ _ _
  have hz (i : Band.ModeIndex Q Δ 3) (hi : modeDegree v 3 i ≠ P.energy) : c i = 0 := by
    rw [show c i = ⟪b i,Z⟫ from b.repr_apply_apply Z i,real_inner_comm]
    exact orthogonal v.system hy ((modeFrame v 3).law i) hi
  let X := letter P
  have hl (n : ℕ) : Band.read v hy (piece X n) =
      ∑ i, c i * Band.readings v 3 (piece X n) i := by
    obtain ⟨f,hf⟩ := v.representative _ (piece_local X n)
    rw [Band.read_cylinder v hy hf,hp,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : modeDegree v 3 i = P.energy
    · rw [Band.readings_local v 3 hf,hi,mul_left_comm]
    rw [hz i hi,zero_mul,zero_mul,mul_zero]
  have hsum : HasSum (fun n => ∑ i, c i * Band.readings v 3 (piece X n) i)
      (∑ i, c i * Band.readings v 3 X i) :=
    hasSum_sum fun i _ => ((Band.read_controlled v ((modeFrame v 3).law i)).read_sum X).mul_left _
  refine (((Band.read_controlled v hy).read_sum X).unique (hsum.congr_fun hl)).trans ?_
  rw [hp]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : modeDegree v 3 i = P.energy
  · exact congrArg (c i * ·) (h.exact_read ⟨i,hi⟩)
  rw [hz i hi,zero_mul,zero_mul]

theorem coordinate (W : Band.Spectrum s T) (i : Band.ModeIndex Q Δ T) :
    Band.readings v T (letter P) i = ⟪x,modeVector v T i⟫ := by
  by_cases hi : modeDegree v T i = P.energy
  · have he (d : ℝ) (hy : Eigen G Δ d (modeVector v T i)) (hd : d = P.energy) :
        Band.read v hy (letter P) = ⟪x,modeVector v T i⟫ := by
      subst d
      exact h.read hy
    exact he _ ((modeFrame v T).law i) hi
  rw [orthogonal v.system h.eigen ((modeFrame v T).law i) hi]
  have hr := Band.readings_atEnergy (d := P.energy) v W.cutoff W.outside (letter P) i
  rw [fixed] at hr
  have hw : (1:ℝ) < width m := one_lt_two.trans v.wide
  have hm : StrictMono (fun t : ℝ => (width m:ℝ)^t) :=
    fun _ _ ht => Real.rpow_lt_rpow_of_exponent_lt hw ht
  by_contra hn
  have he : (1:ℝ) = (width m:ℝ)^(P.energy-modeDegree v T i) := by
    apply mul_right_cancel₀ hn
    simpa only [one_mul] using hr
  exact hi (sub_eq_zero.mp (hm.injective ((Real.rpow_zero _).trans he).symm)).symm

end Represents

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary
end
