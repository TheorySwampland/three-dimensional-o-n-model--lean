module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Full

/-! The one-sided test compares arbitrary cluster laws. Applying it
again to the transformed increment on a smaller patch reverses the
inequality, and removes the distinction between those cluster laws
by the local first-zero criterion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical NonGaussian Collision Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {h r δ : ℝ}
    {A B C : Source} {T : RealTest →ₗ[ℝ] RealTest}

private theorem unique (h₁ : Inverted δ A B) (h₂ : Inverted δ A C) : B = C :=
  funext fun i => SchwartzMap.ext fun x => (h₁ i x).trans (h₂ i x).symm

private theorem pull_add (ht : Acts δ T) (hs : Shape h r)
    (ha : SupportedIn (axialBall h r) A) (hi : Inverted δ A A) (B : Source) :
    T ∘ (A + B) = A + T ∘ B := by
  have hA : T ∘ A = A := unique (ht.inverted hs ha) hi
  funext i
  simp only [Function.comp_apply, Pi.add_apply, map_add, show T (A i) = A i from congrFun hA i]

theorem common_of_test (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Shape h r) (ht : Acts δ T) (ha : SupportedIn (axialBall h r) A)
    (hi : Inverted δ A A) (he : InversionTest ν S p (axialBall h r) A δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ μ ∈ clusterLaws ν S p, ∀ η ∈ clusterLaws ν S p,
      Local.Common μ η (axialBall h r) T A ε := by
  obtain ⟨a,ha',hc⟩ := he
  obtain ⟨L,hL,hl⟩ := ht.size_le hs
  refine ⟨min a (a / L), lt_min ha' (div_pos ha' hL), ?_⟩
  rintro μ hm η hn _ ⟨B,hb,hb',rfl⟩
  have hAB := ha.add hb
  have hI := ht.supported hs hAB
  apply le_antisymm
  · obtain ⟨C,hC,hlim⟩ := hc B hb (hb'.trans_le (min_le_left ..))
    rw [unique hC (ht.inverted hs hAB)] at hlim
    exact compare_mesh hν hS hp hm hn hAB.valid hI.valid hlim
  · have hsmall := (hl B hb).trans_lt ((lt_div_iff₀' hL).mp (hb'.trans_le (min_le_right ..)))
    obtain ⟨C,hC,hlim⟩ := hc _ (ht.supported hs hb) hsmall
    rw [← pull_add ht hs ha hi B] at hC hlim
    have h₂ : T ∘ (T ∘ (A + B)) = A + B :=
      funext fun i => ht.twice (hs.good (hAB.inside i))
    rw [unique hC (ht.inverted hs hI), h₂] at hlim
    exact compare_mesh hν hS hp hn hm hI.valid hAB.valid hlim

theorem reduce (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : GaussianProbe p) (hs : Shape h r) (ht : Acts δ T) (ha : SupportedIn (axialBall h r) A)
    (hi : Inverted δ A A) (he : InversionTest ν S p (axialBall h r) A δ) :
    HasFullLimit ν S ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ μ ∈ clusterLaws ν S p,
      Local.Common μ μ (axialBall h r) T A ε := by
  obtain ⟨ε,he,hc⟩ := common_of_test hν hS hp.ne_zero hs ht ha hi he
  refine ⟨?_, ε, he, fun μ hm => hc μ hm μ hm⟩
  refine (full_limit_iff_local_convergence ν S hν hS p hp _ hs.isOpen hs.bounded hs.nonempty A ha).mpr
    ((local_iff_common hν hS hp.ne_zero ha).mpr ⟨ε,he,?_⟩)
  exact fun B hb μ hm η hn => (hc μ hm η hn B hb).trans (hc η hn η hn B hb).symm

variable {z : UnitFn} {μ : FieldLaw 2} {Δ ε : ℝ}

theorem to_unit (hc : ∀ η ∈ clusterLaws ν S p, Local.Common η η (axialBall h r) T A ε)
    (hu : Input ν S z μ Δ) (hp : p ≠ 0) (hs : Shape h r) (ht : Acts δ T)
    (ha : SupportedIn (axialBall h r) A) : Local.Common μ μ (axialBall h r) T A ε := by
  obtain ⟨η,hη,hm⟩ := competing_cluster hu.free hu.raw hp (competing hu)
  intro B hb
  have hv := supported_of_patch ha hb
  exact eq_of_multiple (cluster_regular hu.free hu.raw hp hη) hm hv.valid (ht.supported hs hv).valid
    (hc η hη B hb)

theorem test_of_common (hu : Input ν S z μ Δ) (hp : p ≠ 0) (hs : Shape h r)
    (ht : Acts δ T) (ha : SupportedIn (axialBall h r) A) (he : 0 < ε)
    (hc : Local.Common μ μ (axialBall h r) T A ε) :
    InversionTest ν S p (axialBall h r) A δ := by
  obtain ⟨η,hη,hn,_⟩ := full_probe_limit hu.free hu.raw hp (full hu)
  have hm := competitors_multiple hu.free hu.raw hp (full hu) η μ
    (competitor hη.1 hn) (competing hu)
  refine ⟨ε,he,fun B hb hb' => ⟨_,ht.inverted hs (ha.add hb),?_⟩⟩
  have hv := (ha.add hb).valid
  have hw := (ht.supported hs (ha.add hb)).valid
  exact mesh_of_eq hu.free hu.raw hη hv hw
    (eq_of_multiple (regular hu) hm hv hw (hc _ ⟨B,hb,hb',rfl⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
