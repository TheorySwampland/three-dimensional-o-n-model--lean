module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.ExteriorScore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.FieldCoupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Approximation

/-! Approximate a realized spin observation using a decision on the
limiting exterior magnetic record. This applies to observations with
no locality, provided their projected limit is seen on that record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction
open QFTInfra.Foundation Recovery
open Recovery.Strong Recovery.Block

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {V : Set (Point 2)}
  {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
  {π : ℕ → Ξ → Spin} {G : Ξ → Field 2} {F : Field 2 →ᵇ ℝ}

open Recovery.Smooth
open Recovery.Block.Joint (mean_of_square unit_memLp)

theorem exposure_score {X : ℕ → Reading} {y : Field 2 → ℝ}
    (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = Q.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => Window.normalized h n (π n ξ) f) atTop (fun ξ => G ξ f))
    (hx : ∀ n, Valid (X n)) (hs : Seen Q V y) (hy : Measurable y)
    (hb : ∀ ω, y ω ∈ Set.Icc (0:ℝ) 1)
    (he : Tendsto (fun n => ∫ ξ, (X n (π n ξ) - y (G ξ)) ^ 2 ∂ρ) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Decision (Exterior.Window V), ∀ᶠ n in atTop,
      loss vacuum (X n) (outside h g n) < δ := by
  have hv (n) : ρ.map (π n) = vacuum := (hl n).trans (congrArg ProbabilityMeasure.toMeasure
    (StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi))
  obtain ⟨g,hg'⟩ := hs.score hy hb (show 0 < δ/3 by positivity)
  let T := exteriorTest g
  have ht' := coupled_score h hν hS hp hl hG hg ht T
  have hm (n) := outside_valid h hS g n
  have hw : Tendsto (fun n => ∫ ξ, |X n (π n ξ) - y (G ξ)| ∂ρ) atTop (𝓝 0) :=
    mean_of_square (f := fun n => X n ∘ π n) (g := y ∘ G)
      (fun n => unit_memLp ((hx n).1.comp (hp n)) (fun _ => (hx n).2 _))
      (unit_memLp (hy.comp hG) (fun _ => hb _)) he
  have ht'' : Tendsto (fun n => ∫ ξ, |outside h g n (π n ξ) - T (G ξ)| ∂ρ) atTop (𝓝 0) :=
    mean_of_square (f := fun n => outside h g n ∘ π n) (g := T ∘ G)
      (fun n => unit_memLp ((hm n).1.comp (hp n)) (fun _ => (hm n).2 _))
      (unit_memLp (T.continuous.measurable.comp hG) (fun _ => g.bound _)) ht'
  rw [← hg,integral_map (f := fun ω => |y ω - exteriorTest g ω|) hG.aemeasurable
    (hy.sub T.continuous.measurable).abs.aestronglyMeasurable] at hg'
  refine ⟨g,?_⟩
  filter_upwards [hw.eventually_lt_const (by positivity : 0 < δ/3),
    ht''.eventually_lt_const (by positivity : 0 < δ/3)] with n hn hn'
  have hx' := (unit_memLp ((hx n).1.comp (hp n)) (τ := ρ)
    (fun _ => (hx n).2 _)).integrable one_le_two
  have hy' := (unit_memLp (hy.comp hG) (τ := ρ)
    (fun _ => hb _)).integrable one_le_two
  have hc := (unit_memLp ((hm n).1.comp (hp n)) (τ := ρ)
    (fun _ => (hm n).2 _)).integrable one_le_two
  have hd := (unit_memLp (T.continuous.measurable.comp hG) (τ := ρ)
    (fun _ => g.bound _)).integrable one_le_two
  rw [loss,← hv n,integral_map (f := fun σ => |X n σ - outside h g n σ|) (hp n).aemeasurable
    ((hx n).1.sub (hm n).1).abs.aestronglyMeasurable]
  have hi := (hx'.sub hy').abs
  have hj := (hy'.sub hd).abs
  have hk := (hc.sub hd).abs
  refine lt_of_le_of_lt (integral_mono (hx'.sub hc).abs (hi.add (hj.add hk)) fun ξ => ?_) ?_
  · exact (abs_sub_le _ (y (G ξ)) _).trans (add_le_add le_rfl
      ((abs_sub_le _ (T (G ξ)) _).trans_eq (congrArg (_ + ·) (abs_sub_comm ..))))
  rw [integral_add' hi (hj.add hk),integral_add' hj hk]
  exact (add_lt_add hn (add_lt_add hg' hn')).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
