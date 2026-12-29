module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Ordered.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Ordered.Vector
import Mathlib.Tactic.Abel

/-! Use the ordered spacetime differences of a real configuration.
The shift to the insertion midpoint drops out of every real vacuum
reading by translation invariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Ordered

open Critical Critical.Rotation QFTInfra.Foundation OSReconstruction
open Critical.Reconstruction.Chain (step points region points_spaced vacuum_vector)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinatePacketTransverse_at_axis)
open scoped InnerProductSpace

variable {k : ℕ} {X : Config 2 (k+1)} {ε r : ℝ} {z : ℂ}

def gap (X : Config 2 (k+1)) (ε : ℝ) (z : ℂ) : Fin k → ℂ :=
  fun j => ε + z * ((X j.succ 0 - X j.castSucc 0 : ℝ) : ℂ)

def delay (X : Config 2 (k+1)) (ε r : ℝ) : Fin k → ℝ :=
  fun j => slice X ε r j.succ 0 - slice X ε r j.castSucc 0

def spatial (X : Config 2 (k+1)) (j : Fin k) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i => X j.succ i.succ - X j.castSucc i.succ)

theorem gap_diff (X : Config 2 (k+1)) (ε : ℝ) : Differentiable ℂ (gap X ε) :=
  differentiable_pi.mpr fun i => by unfold gap; fun_prop

theorem gap_real (X : Config 2 (k+1)) (ε r : ℝ) :
    gap X ε (r:ℂ) = fun j => (delay X ε r j : ℂ) := by
  funext j
  simp [gap,delay,slice]
  ring

theorem delay_gt (he : 0 < ε) (hz : z ∈ domain X ε) (i : Fin k) :
    ε/2 < delay X ε z.re i :=
  separated he hz _ _ Fin.castSucc_lt_succ

theorem gap_mem (he : 0 < ε) (hz : z ∈ domain X ε) :
    gap X ε z ∈ region k (ε/2) := by
  intro j
  have hh := congrArg Complex.re (congrFun (gap_real X ε z.re) j)
  refine (delay_gt he hz j).trans_eq ?_
  simpa [gap] using hh.symm

theorem step_eq (X : Config 2 (k+1)) (ε r : ℝ) (j : Fin k) :
    step 0 (delay X ε r j) (spatial X j) =
      slice X ε r j.succ - slice X ε r j.castSucc := by
  funext i
  cases i using Fin.cases with
  | zero => rw [Reconstruction.Chain.step_time]; rfl
  | succ i =>
    have h := coordinatePacketTransverse_at_axis 0 (spatial X j) i
    rw [Fin.zero_succAbove] at h
    simp only [step,Pi.add_apply,Pi.smul_apply,h]
    simp [axis,spatial,slice]

theorem points_eq (X : Config 2 (k+1)) (ε r t : ℝ) :
    points 0 t (delay X ε r) (spatial X) =
      fun i => slice X ε r i + (-slice X ε r 0 + (t/2) • axis 0) := by
  funext i a
  induction i using Fin.induction with
  | zero => simp [Reconstruction.Chain.points]
  | succ i ih =>
    simp only [Reconstruction.Chain.points,Pi.add_apply] at ih ⊢
    rw [diffVarSection_succ,step_eq,Pi.sub_apply,add_right_comm,ih]
    abel

theorem real_chart (he : 0 < ε) (hz : (r:ℂ) ∈ domain X ε) :
    slice X ε r ∈ chart (k+1) := by
  have ho := ordered he hz
  exact ⟨0,StrictMono.injective (show StrictMono (fun i => slice X ε r i 0) from
    fun i j hij => (ho i).2 j hij)⟩

theorem value {M : MomentFamily 2} {K : Rotation.Kernel 2}
    {h : Reflected M (coordinateFieldMirror 0)}
    (V : PointFamily h K) (A : Fin 2 → h.gram.Space →L[ℂ] h.gram.Space)
    (hd : ChartDensity M K) (he : 0 < ε)
    (ha : ∀ (j : Fin 2) (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n), Spaced 0 (ε/2) x →
      A j (V.vector n l x) = V.vector (n+1) (Fin.cons j l) (prepend 0 (ε/2) x))
    (l : Fin (k+1) → Fin 2) (hz : (r:ℂ) ∈ domain X ε) :
    ⟪V.vacuum,vector V A (ε/2) k l (gap X ε r) (spatial X)⟫_ℂ =
      K (k+1) l (slice X ε r) := by
  have hτ (j) : ε/2 < delay X ε r j := delay_gt he hz j
  have hp := (points_spaced (i := 0) (half_pos he) hτ (spatial X)).positive (half_pos he)
  rw [gap_real,on_real _ _ _ (half_pos he) ha _ _ _ _ hτ]
  erw [vacuum_vector V _ _ hp,points_eq,Vacuum.chart_translate hd h.invariant _ _ (real_chart he hz)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Ordered
end
