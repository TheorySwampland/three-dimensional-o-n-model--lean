module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Taylor

/-! Use order to dominate an arbitrary positive direction by one reference direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid

open Critical NonGaussian StatisticalMechanics Filter MeasureTheory Real Set
open Stress.Fixed Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Equator.Quiet.Profile
open Equator.Quiet.Sphere
open QFTInfra.Foundation (Point)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a b c : Site → ℝ} {Λ Ω : Finset Site} {i j : Site} {t B C L : ℝ}

variable {X : Observable}


theorem Local.add (ha : Local a) (hb : Local b) : Local (a+b) := by
  simpa only [neg_one_smul,sub_neg_eq_add] using ha.sub (hb.smul (-1))

theorem tilt_add (ha : Local a) (hb : Local b) (σ : SpinConfiguration 2) :
    tilt (a+b) σ = tilt a σ * tilt b σ := by
  have he := field_sub ha (hb.smul (-1)) σ
  rw [field_smul,neg_one_smul,sub_neg_eq_add,neg_one_mul,sub_neg_eq_add] at he
  exact (congrArg exp he).trans (exp_add ..)

theorem tilt_pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable)
    (ha : Local a) (hb : Local b) :
    pairing ν (fun σ => X σ * tilt a σ) (tilt b) = pairing ν X (tilt (a+b)) := by
  simp only [pairing,tilt_add ha hb,mul_assoc]

theorem Positive.field_bound (h : Positive ν X) (ha : Local a) (hb : Local b) (he : 0 ≤ a)
    {r : ℝ} (hr : 0 ≤ r) (hle : ∀ i, |b i| ≤ r*a i) :
    |pairing ν X (field b)| ≤ r * pairing ν X (tilt a) := by
  have hp := h.mono_field hb (ha.smul r) (fun i => (le_abs_self _).trans (hle i))
  have hn := h.mono_field (ha.smul (-r)) hb (fun i => by
    simpa only [Pi.smul_apply,smul_eq_mul,neg_mul] using (abs_le.mp (hle i)).1)
  rw [pairing_field_smul] at hp
  rw [pairing_field_smul,neg_mul] at hn
  exact (abs_le.mpr ⟨hn,hp⟩).trans (mul_le_mul_of_nonneg_left (h.one_le ha he) hr)

theorem Positive.perturb (h : Positive ν X) (ha : Local a) (hb : Local b)
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (h₀ : 0 ≤ b) (hle : b ≤ r • a) :
    |pairing ν X (tilt ((-1:ℝ) • b)) - ((∫ σ, X σ ∂ν.toMeasure) - pairing ν X (field b))| ≤
      r^2 * pairing ν X (tilt a) := by
  let d := r⁻¹ • b
  have hd := hb.smul r⁻¹
  have heq : r • d = b := smul_inv_smul₀ hr.1.ne' b
  have hpos : 0 ≤ d := smul_nonneg (inv_nonneg.mpr hr.1.le) h₀
  have hdle : d ≤ a := by
    intro i
    exact (inv_mul_le_iff₀ hr.1).mpr (hle i)
  have hx := h.remainder hd hpos (r := -r) (by rw [abs_neg,abs_of_pos hr.1]; exact hr.2)
  have hlin := pairing_field_smul ν X d r
  rw [heq] at hlin
  have hid : (-r) • d = (-1:ℝ) • b := by rw [neg_smul,heq,neg_one_smul]
  rw [hid,neg_mul,← hlin,← sub_eq_add_neg,neg_sq] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left (h.mono_tilt hd ha hpos hdle) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
