module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Direction
public import NonzeroQFT.HankelLaplace

/-! The positive-axis spectrum of a variable-temperature realization.
A lattice delay and a lattice step are chosen independently. Their
finite Hankel forms still use a single row and a single normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open Length (Band)
open QFTInfra.Foundation (Point)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
    {η c C r : ℝ}

theorem lattice (β : Band) : HankelPositive (axial (XY.freeState β)) := by
  have h := Length.input β
  have ht := axis_hankel h.reflected h.symmetric 0 (fun _ : Unit => 0)
    (fun _ => rfl) (fun _ => 1)
  have he : layerCorrelation (XY.freeState β) (Pi.single 0 1) (fun _ : Unit => 0)
      (fun _ => 1) = axial (XY.freeState β) := by
    funext n
    have hn : n • (Pi.single 0 1 : Site) = Pi.single 0 (n : ℤ) := by
      funext i
      by_cases hi : i = 0 <;> simp [hi]
    simp only [layerCorrelation,Fintype.sum_unique,one_mul,hn,sub_self,add_zero]
    rfl
  rwa [he] at ht

theorem limit (h : Realization S b a z P) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hr : 0 < r)
    {f : ℕ → ℕ} (hf : Tendsto (fun i => (a i).val * f i) atTop (𝓝 r)) :
    Tendsto (fun i => (z i).val ^ 2 * axial (XY.freeState (b i)) (f i))
      atTop (𝓝 (profile P r)) := by
  obtain ⟨D,hD,hb⟩ := hg.bound hη hc S
  have hx : (Pi.single 0 r : Point 2) ≠ 0 := fun he =>
    hr.ne' (by simpa using congrFun he 0)
  exact (moving_limit hS h.fine hD (hb b a z P h) h.field hx (position_axis hf)).1

theorem step (ha : Vanishing a) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun i => (a i).val * distance (a i) t) atTop (𝓝 t) := by
  rcases ht.eq_or_lt with he | he
  · subst t
    simp [distance]
  exact distance_limit ha he

theorem hankel (h : Realization S b a z P) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hr : 0 < r) (k : ℕ) :
    HankelPositive (fun i : ℕ => profile P (r + i / (k:ℝ))) := by
  let v (j : ℕ) := distance (a j) (k:ℝ)⁻¹
  let f (i j : ℕ) := distance (a j) r + v j * i
  have hl (i : ℕ) : Tendsto (fun j => (a j).val * f i j) atTop (𝓝 (r + i / (k:ℝ))) := by
    rw [div_eq_inv_mul]
    have hv := step h.fine (show 0 ≤ (k:ℝ)⁻¹ by positivity)
    refine ((distance_limit h.fine hr).add (hv.mul_const (i:ℝ))).congr fun j => ?_
    simp only [f,v,Nat.cast_add,Nat.cast_mul,mul_add,mul_assoc]
  have hv (i : ℕ) := limit h hS hg hη hc (show 0 < r+i/(k:ℝ) by positivity) (hl i)
  intro ι _ d u l
  apply ge_of_tendsto (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => (hv (l+d i+d j)).const_mul (u i*u j))
  refine Eventually.of_forall fun n => ?_
  have he := lattice (b n) ι (fun i => v n * d i) u (f l n)
  refine (mul_nonneg (sq_nonneg (z n).val) he).trans_eq ?_
  simp only [Finset.mul_sum,f,Nat.mul_add,← Nat.add_assoc]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
