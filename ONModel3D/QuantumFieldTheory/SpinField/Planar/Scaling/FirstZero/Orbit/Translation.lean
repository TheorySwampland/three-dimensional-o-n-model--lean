module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Translation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Motion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import NonzeroQFT.EuclideanTranslationTest

/-! Translate the entire positive packet by one dyadic displacement
on every finer mesh. Continuity of the reconstructed joint test
extends the resulting bound to arbitrary small displacements.
The radius and constant work on every sampled tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision Filter QFTInfra.Foundation
open Critical.Rotation (productTest productTest_apply moment_product)
open NonGaussian.Harmonic
open NonGaussian.Harmonic.Magnetic (mesh)
open Return (Tail)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (continuous_schwartz_shift shiftProbe shiftProbe_apply IsUnitBumpAt latticePoint)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ} {S : LatticeFamily} {μ : FieldLaw 2} {U : Tail}

private theorem shift_product (k : ℕ) (f g : RealTest) :
    Continuous (fun u : Point 2 => productTest
      (Fin.append (fun _ : Fin k => shiftProbe u f) (fun _ : Fin k => g))) := by
  let v (u : Point 2) := Fin.append (fun _ : Fin k => u) (fun _ : Fin k => (0 : Point 2))
  have hv : Continuous v := by
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [v, Fin.append_left, Fin.append_right] <;> fun_prop
  let F := Fin.append (fun _ : Fin k => f) (fun _ : Fin k => g)
  refine ((continuous_schwartz_shift (productTest F)).comp hv).congr fun u => ?_
  apply SchwartzMap.ext
  intro x
  change productTest F (x - v u) = _
  simp only [productTest_apply, Fin.prod_univ_add, F, v, Pi.sub_apply, Fin.append_left,
    Fin.append_right, sub_zero, shiftProbe_apply]

theorem Snapshot.continuous_shift_repeated (h : Snapshot ν S z μ U) (k : ℕ) (f g : RealTest) :
    Continuous (fun u : Point 2 => repeated μ k (shiftProbe u f) g) := by
  obtain ⟨M, W, hm, _⟩ := h.reconstructs
  refine Complex.continuous_re.comp (f := fun u =>
    moment μ (List.replicate k (shiftProbe u f)) (List.replicate k g)) ?_
  have he (u : Point 2) := Collision.Word.expansion h.regular.products
    (fun _ : Fin k => shiftProbe u f) (fun _ : Fin k => g)
  simp only [List.ofFn_const] at he
  simp_rw [he]
  refine continuous_finsetSum _ fun l _ => continuous_const.mul ?_
  exact ((M _ l).continuous.comp (shift_product k f g)).congr fun u =>
    moment_product hm l (Fin.append (fun _ : Fin k => shiftProbe u f) (fun _ : Fin k => g))

private theorem finer (m : ℕ) (i : Site) :
    ∀ᶠ j : ℕ in atTop, ∃ w : Site, latticePoint (mesh j).val w = Spatial.point m i := by
  filter_upwards [eventually_ge_atTop m] with j hj
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
  refine ⟨((2:ℕ)^l) • i, ?_⟩
  change Spatial.point _ _ = _
  funext d
  rw [Spatial.point_apply, Spatial.point_apply, Pi.smul_apply, nsmul_eq_mul,
    Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_comm ((2:ℝ)^m)]
  exact mul_div_mul_left _ _ (pow_ne_zero _ two_ne_zero)

theorem uniform_translation_on (h : SeparatedBound ν z) (k : ℕ) (x y : Point 2) (hxy : x ≠ y) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {S : LatticeFamily} {μ : FieldLaw 2} {U : Tail},
      Snapshot ν S z μ U → ∀ f g : RealTest, IsUnitBumpAt f x δ → IsUnitBumpAt g y δ →
      ∀ u, Split.OnGrid u → ‖u‖ ≤ δ →
        |repeated μ k (shiftProbe u f) g - repeated μ k f g| ≤ C * ‖u‖ := by
  obtain ⟨δ,C,hδ,hC,ht⟩ := Split.travel_on h k x y hxy
  refine ⟨δ/2,C,half_pos hδ,hC,?_⟩
  intro S μ U hs f g hf hg u _ hu
  have hr (F : RealTest) : Tendsto (fun j => repeated (lawAt ν S z j) k F g)
      (U.val : Filter ℕ) (𝓝 (repeated μ k F g)) :=
    (Complex.continuous_re.tendsto _).comp (hs.tendsto (List.replicate k F) (List.replicate k g))
  have ha := mesh_tendsto U
  have hm : Tendsto (fun j => gridMass (mesh j) f ^ k * gridMass (mesh j) g ^ k)
      (U.val : Filter ℕ) (𝓝 1) := by
    have hp := ((Collision.tendsto_gridMass f).comp ha).pow k
    have hq := ((Collision.tendsto_gridMass g).comp ha).pow k
    simpa only [Function.comp_apply, hf.mass, hg.mass, one_pow, one_mul] using hp.mul hq
  have hu' : Tendsto (fun m => Spatial.point m (Spatial.index m u)) atTop (𝓝 u) :=
    Spatial.grid_limit tendsto_id tendsto_const_nhds
  have hv := (hs.continuous_shift_repeated k f g).continuousAt.tendsto.comp hu'
  refine le_of_tendsto_of_tendsto (hv.sub_const (repeated μ k f g)).abs (hu'.norm.const_mul C) ?_
  filter_upwards [hu'.norm.eventually_le_const (hu.trans_lt (half_lt_self hδ))] with m hm'
  let w := Spatial.point m (Spatial.index m u)
  have hc := hm.mul_const (C * ‖w‖)
  rw [one_mul] at hc
  refine le_of_tendsto_of_tendsto ((hr (shiftProbe w f)).sub (hr f)).abs hc ?_
  filter_upwards [ha.eventually ht,(finer m (Spatial.index m u)).filter_mono U.property] with j hj hw
  obtain ⟨v,hv⟩ := hw
  change latticePoint (mesh j).val v = w at hv
  change ‖w‖ ≤ δ at hm'
  rw [← hv] at hm' ⊢
  exact Split.Translation.lattice_bound hs.raw (mesh j) v k
    (hf.mono (half_le_self hδ.le)) (hg.mono (half_le_self hδ.le))
    (fun p q hp hq => hj p q hp hq v hm')

theorem Snapshot.translation (h : Snapshot ν S z μ U) : Split.Translation μ := by
  intro k x y hxy
  obtain ⟨δ,C,hδ,hC,hs⟩ := uniform_translation_on h.toSeparatedBound k x y hxy
  exact ⟨δ,C,hδ,hC,hs h⟩

theorem Sample.continuous_shift_repeated (h : Sample ν S z μ Δ U) (k : ℕ) (f g : RealTest) :
    Continuous (fun u : Point 2 => repeated μ k (shiftProbe u f) g) :=
  h.snapshot.continuous_shift_repeated k f g

theorem uniform_translation (h : Regular ν z Δ) (k : ℕ) (x y : Point 2) (hxy : x ≠ y) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {S : LatticeFamily} {μ : FieldLaw 2} {U : Tail},
      Sample ν S z μ Δ U → ∀ f g : RealTest, IsUnitBumpAt f x δ → IsUnitBumpAt g y δ →
      ∀ u, Split.OnGrid u → ‖u‖ ≤ δ →
        |repeated μ k (shiftProbe u f) g - repeated μ k f g| ≤ C * ‖u‖ := by
  obtain ⟨δ,C,hδ,hC,he⟩ := uniform_translation_on h.separated k x y hxy
  exact ⟨δ,C,hδ,hC,fun hs => he hs.snapshot⟩

theorem Sample.translation (h : Sample ν S z μ Δ U) : Split.Translation μ :=
  h.snapshot.translation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
