module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Linear.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Alphabet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Convergence

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic

open Filter Asymptotics Module Chain.Scale
open UniqueCFT.Rigidity.Arc (complexSeries)
open Layer.Word Residue Residue.Restriction Meet Meet.Detection
open Meet.Trajectory Meet.Posterior
open scoped Topology Chain.Scale.Nearby

variable {ι A X : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {b : Basis ι ℝ X}
    {σ E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter σ}
    {p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ}
    {v : FormalMultilinearSeries ℝ ℝ X} {a : Terminal.Arc ι}
    {c : Letter.Pattern A → ℝ}

/-- The scalar expansion of any actual cylinder on a fixed real arc. -/
theorem cylinder_limit {u : ℤ → Reference.Expansion σ A X}
    (h : Limits l b u p) (hv : v 0 = 0) (ha : IsLocalHom a)
    (hr : Fixed.Represents a (Fixed.chart b v)) (x : Letter.Pattern A) (k : ℕ) :
    Tendsto (fun s => (((u 0 x.1 x.2 s).comp v).coeff k : ℂ)) l
      (𝓝 (PowerSeries.coeff k (a (complexSeries ι (p 0 x))))) := by
  have he (d : ι →₀ ℕ) : Tendsto
      (fun s => MvPowerSeries.coeff d (Fixed.word b (u 0 x.1 x.2 s))) l
      (𝓝 (MvPowerSeries.coeff d (complexSeries ι (p 0 x)))) :=
    (Complex.continuous_ofReal.tendsto _).comp (h 0 x d)
  exact (Fixed.arc_limit ha he k).congr fun _ => Linear.word_coeff b _ v hv a ha hr k

open Meet.Resolvent

variable [Fintype A] [l.NeBot]
    {B : Reading.Tests A E} {t : Base σ V (E →L[ℝ] ℝ)}
    {r : σ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}

/-- Recover a whole weighted row by the same norm estimate that
bounds the actual posterior. The stationary comparison only uses
the order k coefficients of the individual cylinders. -/
theorem row_limit (h : Limits l b (B.cylinders.words t r) p)
    (hv : v 0 = 0) (ha : IsLocalHom a) (hr : Fixed.Represents a (Fixed.chart b v))
    (hc : ∀ x, 0 < c x) (hb : ∀ x, c x * ‖B.word x.1 x.2‖ ≤ 1)
    (hdec : Tendsto (fun x => c x * ‖B.word x.1 x.2‖) cofinite (𝓝 0))
    (hs : BoundedCoeff l (signal t r 0)) (k : ℕ) (z : Nearby.TableSpace A)
    (hz : ∀ x, (c x:ℂ) * PowerSeries.coeff k (a (complexSeries ι (p 0 x))) = (z x:ℂ)) :
    Tendsto (fun s => pull (Report.raw (Alphabet.read B c hc hb) t r) (fun _ => v) s k) l
      (𝓝 z) := by
  let M := Alphabet.read B c hc hb
  let P := fun s => ((signal t r 0 s).comp v).coeff k
  have hu (x : Letter.Pattern A) : Tendsto (fun s => M (P s) x) l (𝓝 (z x)) := by
    have he := (cylinder_limit h hv ha hr x k).const_mul (c x:ℂ)
    rw [hz] at he
    have hy := (Complex.continuous_re.tendsto _).comp he
    rw [Complex.ofReal_re] at hy
    refine hy.congr fun s => ?_
    simp only [Function.comp_apply,← Complex.ofReal_mul,Complex.ofReal_re,
      Cylinders.words,linear_coeff,Reading.Tests.entry]
    rfl
  have hh := Tail.limit M (Alphabet.read_apply B c hc hb) hdec (Tail.arc_bound hs v k) hu
  refine hh.congr fun s => ?_
  rw [Restriction.pull,Report.raw,linear_coeff]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic
end
