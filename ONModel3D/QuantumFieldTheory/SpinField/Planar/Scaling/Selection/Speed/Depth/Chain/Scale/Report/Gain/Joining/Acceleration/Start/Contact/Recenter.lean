module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Center

/-! A finite set of velocity and endpoint indices shares one geometric coefficient bound and one neighborhood of admissible centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Contact

open QFTInfra.Foundation (Point radius)
open Network.Flow.Room
open Network.Volume (unitVolume unitVolume_pos)
open Support (Carrier Fiber)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {r u K ε : ℝ} {X Y : Finset Site} {a : Fin w.1} {η : Wide}

open Filter
open scoped NNReal Topology

variable {d : ℕ} {s : ℝ≥0} {t c : ℝ}

abbrev Key (F : Frame κ) (d : ℕ) := End F × Fin d

structure Plan (F : Frame κ) (f : Key F d → ℝ → Table.Map (Index d))
    (K t : ℝ) where
  one : 1 ≤ K
  radius : Key F d → ℝ≥0
  small : ∀ i, ‖t‖ < (radius i : ℝ)
  series : ∀ i, Series (f i) K (radius i) t

theorem plan {f : Key F d → ℝ → Table.Map (Index d)} (h : ∀ i, AnalyticAt ℝ (f i) 0) :
    ∃ K ≥ (1:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), Nonempty (Plan F f K t) := by
  choose M hM s _hs hs using fun i => center (f i) (h i)
  let K := 1 + ∑ i, M i
  have hp (i) : 0 ≤ M i := zero_le_one.trans (hM i)
  have h₁ : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hp i)
  have h₂ (i) : M i ≤ K :=
    (Finset.single_le_sum (f := M) (fun j _ => hp j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨K,h₁,?_⟩
  filter_upwards [eventually_all.mpr hs] with t ht
  let e := fun i => Classical.choice (ht i).2
  exact ⟨⟨h₁,s,fun i => (ht i).1,fun i => ⟨(e i).z,fun j => ((e i).bound j).trans
    (pow_le_pow_left₀ (hp i) (h₂ i) _),(e i).sum⟩⟩⟩

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
