module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Tracks
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Arc

/-! Evaluate a finite terminal test on the actual layer selected by
its depth. The entire observation is made before restricting to a formal
arc, including all randomizations of the channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset Filter WordJet PowerSeries Module Residue
open UniqueCFT.Rigidity.Arc (complexSeries)
open scoped Topology Classical

variable {σ : Type*} {A X ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {l : Filter σ} {b : Basis ι ℝ X}
    {p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ}
    {v : FormalMultilinearSeries ℝ ℝ X} {a : Terminal.Arc ι}
    {u : ℤ → Reference.Expansion σ A X}

def ray (P : FormalMultilinearSeries ℝ X ℝ) (x : X) : Direction :=
  PowerSeries.mk fun k => P k (fun _ => x)

omit [FiniteDimensional ℝ X] in
theorem ray_graded (P : FormalMultilinearSeries ℝ X ℝ) : Arm.Graded (ray P) :=
  fun k => ⟨P k,fun _ => by rw [ray,coeff_mk]⟩

theorem ray_path (hv : v 0 = 0) (P : FormalMultilinearSeries ℝ X ℝ) (k : ℕ) :
    coeff k (path v (ray P)) = (P.comp v).coeff k :=
  path_diag hv P (fun _ _ => by rw [ray,coeff_mk]) _

theorem ray_limit (h : Selection.Layer.Word.Limits l b u p) (hv : v 0 = 0)
    (ha : IsLocalHom a) (hr : Fixed.Represents a (Fixed.chart b v))
    (j : ℤ) (x : Letter.Pattern A) (k : ℕ) :
    Tracks l k (fun s => path v (ray (u j x.1 x.2 s))) (a (complexSeries ι (p j x))) := by
  have he (d : ι →₀ ℕ) : Tendsto
      (fun s => MvPowerSeries.coeff d (Fixed.word b (u j x.1 x.2 s))) l
      (𝓝 (MvPowerSeries.coeff d (complexSeries ι (p j x)))) :=
    (Complex.continuous_ofReal.tendsto _).comp (h j x d)
  intro n _
  refine (Fixed.arc_limit ha he n).congr fun s => ?_
  rw [ray_path hv,Magnetic.Linear.word_coeff b _ v hv a ha hr n]

variable [Fintype A] {S : Finset Site}

def test (u : ℤ → Reference.Expansion σ A X) (s : σ) (j : ℤ)
    (f : (↥S → A) → ℝ) (x : X) : Direction :=
  ∑ w, C (f w) * ray (u j S w s) x

def target (a : Terminal.Arc ι) (p : Letter.Pattern A → MvPowerSeries ι ℝ)
    (f : (↥S → A) → ℝ) : PowerSeries ℂ :=
  ∑ w, C (Complex.ofReal (f w)) * a (complexSeries ι (p ⟨S,w⟩))

omit [FiniteDimensional ℝ X] in
theorem test_graded (u : ℤ → Reference.Expansion σ A X) (s : σ) (j : ℤ)
    (f : (↥S → A) → ℝ) : Arm.Graded (test u s j f) :=
  Arm.Graded.sum fun w _ => (Arm.Graded.constant (f w)).mul (ray_graded _)

omit [FiniteDimensional ℝ X] in
theorem test_zero (u : ℤ → Reference.Expansion σ A X) (s : σ) (j : ℤ)
    (f : (↥S → A) → ℝ) (x : X) :
    coeff 0 (test u s j f x) = ∑ w, f w * Selection.Path.origin (u j S w s) := by
  simp only [test,map_sum,coeff_C_mul,ray,coeff_mk]
  refine sum_congr rfl fun w _ => ?_
  exact congrArg (f w * ·) (congrArg (u j S w s 0) (Subsingleton.elim _ _))

theorem test_limit (h : Selection.Layer.Word.Limits l b u p) (hv : v 0 = 0)
    (ha : IsLocalHom a) (hr : Fixed.Represents a (Fixed.chart b v))
    (j : ℤ) (f : (↥S → A) → ℝ) (k : ℕ) :
    Tracks l k (fun s => path v (test u s j f)) (target a (p j) f) := by
  have he (s) : path v (test u s j f) =
      ∑ w, C (f w) * path v (ray (u j S w s)) := by
    unfold test
    rw [path_sum hv (fun w _ => (Arm.Graded.constant (f w)).mul (ray_graded (u j S w s)))]
    refine sum_congr rfl fun w _ => ?_
    rw [path_mul hv (Arm.Graded.constant (f w)) (ray_graded _),path_constant hv]
  simp only [he]
  exact Tracks.sum fun w _ => (Tracks.fixed (f w)).mul (ray_limit h hv ha hr j ⟨S,w⟩ k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
