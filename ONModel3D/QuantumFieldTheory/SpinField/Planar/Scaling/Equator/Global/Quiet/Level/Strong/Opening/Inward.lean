module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Slit
public import UniqueCFT.Entropy.Isolated.Open

/-! A strict lower bound on a reading survives a small inward
motion of its condition. Keep one finite test and use inner
continuity only on its larger partner. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening

open Set
open Refined.Cell (Seam)
open UniqueCFT.Entropy.Sweep (PlanarLocal)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K b w h ε : ℝ} {D T A B : Set ℂ} {d φ : ℂ → ℝ}
    {M : Set ℂ → VonNeumannAlgebra H} {x : H}

open Filter UniqueCFT.Entropy.Isolated
open scoped Topology

def inset (d : ℂ → ℝ) (s : ℝ) := {z | s < d z}

theorem inset_open (hd : Continuous d) (s : ℝ) : IsOpen (inset d s) :=
  isOpen_lt continuous_const hd

theorem inset_anti (d : ℂ → ℝ) : Antitone (inset d) :=
  fun _ _ h _ hz => lt_of_le_of_lt h hz

theorem inner_strict {F Q : VonNeumannAlgebra H} {D : ℝ → VonNeumannAlgebra H}
    {L : ℝ≥0∞} (hx : ‖x‖ = 1) (hf : Factor F)
    (hm : Antitone D) (ha : Apart F (join (D 0) Q))
    (hs : ∃ σ : ℕ → ℝ, (∀ n, 0 < σ n) ∧
      Inner x (fun n => join (D (σ n)) Q) (join (D 0) Q))
    (hl : L < change x F (D 0) (join (D 0) Q)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), L < change x F (D s) (join (D s) Q) := by
  obtain ⟨σ,hσ,hi⟩ := hs
  have ht := ENNReal.tendsto_ofReal ((hi.mutual_tendsto hx hf ha).sub_const (mutualInfo x F (D 0)))
  obtain ⟨n,hn⟩ := (ht.eventually_const_lt hl).exists
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hσ n))] with s hs hu
  have h₁ := hm (show 0 < s from hs).le
  have h₂ := hm (show s < σ n from hu).le
  refine hn.trans_le (ENNReal.ofReal_le_ofReal (sub_le_sub ?_ ?_))
  · exact hf.mutual_mono hx (join_mono h₂ le_rfl) (ha.mono le_rfl (join_mono h₁ le_rfl))
  exact hf.mutual_mono hx h₁ (ha.mono le_rfl (le_join_left _ _))

local notation "𝓜" => planeNet G.net

theorem inset_inner (m : Seamless 𝓜) (hd : Continuous d) (ha : IsOpen A) (x : H) :
    ∃ σ : ℕ → ℝ, (∀ n, 0 < σ n) ∧
      Inner x (fun n => join (𝓜 (inset d (σ n))) (𝓜 A))
        (join (𝓜 (inset d 0)) (𝓜 A)) := by
  let σ := fun n : ℕ => 1/((n:ℝ)+1)
  have hs (n) : 0 < σ n := by unfold σ; positivity
  have ht : Tendsto σ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Antitone σ := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hij) _)
  let D := fun n => inset d (σ n) ∪ A
  have hn : Monotone D := fun _ _ h => union_subset_union (inset_anti d (hm h)) Subset.rfl
  have he : ⋃ n, D n = inset d 0 ∪ A := by
    refine Subset.antisymm (iUnion_subset fun n =>
      union_subset_union (inset_anti d (hs n).le) Subset.rfl) ?_
    rintro z (hz|hz)
    · obtain ⟨n,hn⟩ := (ht.eventually_lt_const (show 0 < d z from hz)).exists
      exact mem_iUnion.mpr ⟨n,Or.inl hn⟩
    exact mem_iUnion.mpr ⟨0,Or.inr hz⟩
  refine ⟨σ,hs,?_⟩
  have hi := (planeNet_openLimit G.net).inner m.planar.isotone hn
    (fun n => (inset_open hd _).union ha) he x
  simpa only [D,union_net m (inset_open hd _) ha] using hi

theorem inset_strict {L : ℝ≥0∞} (m : Seamless 𝓜) (hd : Continuous d)
    (ha : IsOpen A) (hx : ‖x‖ = 1) (hp : Disjoint (inset d 0 ∪ A) B)
    (hl : L < chargeAt x (𝓜 (inset d 0)) (join (𝓜 (inset d 0)) (𝓜 A)) (𝓜 B)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      L < chargeAt x (𝓜 (inset d s)) (join (𝓜 (inset d s)) (𝓜 A)) (𝓜 B) := by
  by_contra hn
  refine hl.not_ge (chargeAt_le fun F hf hF => le_of_not_gt fun h => ?_)
  have hu := (m.planar.locality hp).symm
  rw [union_net m (inset_open hd _) ha] at hu
  have hm : Antitone (fun s => 𝓜 (inset d s)) :=
    fun _ _ hh => m.planar.isotone (inset_anti d hh)
  apply hn
  exact (inner_strict hx hf hm (hu.mono hF le_rfl) (inset_inner m hd ha x) h).mono
    fun _ ht => ht.trans_le (change_le hf hF _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening
end
