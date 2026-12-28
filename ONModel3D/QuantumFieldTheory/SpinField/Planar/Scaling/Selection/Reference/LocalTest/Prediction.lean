module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Norm

/-! Prediction on the full spatial test space with its stationary expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

variable (e : Estimates hk) (m : ℕ)

def move : Space hk m →ₗ[ℝ] Space hk m :=
  let T := (step hk).toLinearMap.restrict (p := rapid hk) (q := rapid hk)
    (fun f hf => step_mem e ⟨f,hf⟩)
  (encode hk m).toLinearMap.comp (T.comp (encode hk m).symm.toLinearMap)

theorem embed_move (f : Space hk m) :
    embed hk m (move e m f) = step hk (embed hk m f) :=
  embed_encode hk m ⟨_,step_mem e ((encode hk m).symm f)⟩

theorem embed_pow (t : ℕ) (f : Space hk m) :
    embed hk m ((move e m ^ t) f) = (step hk ^ t) (embed hk m f) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,embed_move,ih]

def view (hk : K.push q = q) (m : ℕ) : Space hk (input m) →ₗ[ℝ] Space hk m :=
  (encode hk m).toLinearMap.comp (encode hk (input m)).symm.toLinearMap

theorem forget (f : Space hk (input m)) :
    embed hk m (view hk m f) = embed hk (input m) f :=
  embed_encode hk m ((encode hk (input m)).symm f)

theorem decay (f : Space hk (input m)) (t : ℕ) :
    ‖view hk m ((move e (input m)^t) f -
      (sample (input m) e).law f • (tests (input m) e).one)‖ ≤
        e.r^t * (cost e.H e.s e.C m * ‖f‖) := by
  let g := view hk m ((move e (input m)^t) f -
    (sample (input m) e).law f • (tests (input m) e).one)
  have hh : embed hk m g = centered hk t (embed hk (input m) f) := by
    unfold g
    rw [forget,map_sub,embed_pow,map_smul]
    rw [show embed hk (input m) (tests (input m) e).one = _ from (sample (input m) e).one]
    rfl
  refine le_of_tendsto (sum_embed hk m g).tendsto_sum_nat (Eventually.of_forall fun N => ?_)
  rw [hh]
  obtain ⟨a,rfl⟩ := (encode hk (input m)).surjective f
  rw [embed_encode]
  exact finite e a t m N

def prediction : Prediction (sample (input m) e) (Space hk m) where
  step := move e (input m)
  one := by
    apply embed_injective hk (input m)
    rw [embed_move]
    rw [show embed hk (input m) (tests (input m) e).one = _ from (sample (input m) e).one]
    exact constant hk
  mean f := by
    change (source hk).law (embed hk (input m) (move e (input m) f)) = _
    rw [embed_move,Reading.Orbit.mean]
    rfl
  view := view hk m
  r := e.r
  pos := e.time_pos
  lt := e.time_lt
  C := cost e.H e.s e.C m
  nonneg := cost_nonneg e.space_pos e.nonneg e.H m
  decay := decay e m

def output : Sample ((tests (input m) e).map (prediction e m).view) q where
  embed := embed hk m
  one := (forget m _).trans (sample (input m) e).one
  word S x := (forget m _).trans ((sample (input m) e).word S x)
  positive := Reverse.positive hk

def observation := (prediction e m).sample (output e m)

theorem observed (f : Space hk (input m)) :
    (observation e m).embed ((prediction e m).lift f) = embed hk (input m) f := by
  change embed hk m ((prediction e m).read ((prediction e m).lift f)) = _
  rw [Prediction.read_lift]
  exact forget m f

theorem law : (observation e m).law = (prediction e m).average := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨f,rfl⟩ := (prediction e m).surjective x
  change (source hk).law ((observation e m).embed ((prediction e m).lift f)) = _
  rw [observed]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
