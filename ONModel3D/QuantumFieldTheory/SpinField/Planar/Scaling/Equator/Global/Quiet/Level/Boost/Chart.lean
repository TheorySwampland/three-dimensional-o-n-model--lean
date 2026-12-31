module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Action
public import UniqueCFT.Entropy.Isolated.Open
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The meridian rotation fixes the two half-plane algebras,
by exhaustion away from its pole and half-plane duality. This
allows the advance to be read in the central chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Loop.Time
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Thin (Advance)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : H} {V U : Motion H} {A B : Set ℂ}
    {τ : ℕ → ℝ} {ℱ : Filter Light.Index}

local notation "𝓜" => planeNet G.net

open Corner.Thin (InBand)
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)
open UniqueCFT.Entropy.Notch (half_dual)
variable {d b : ℝ} {k : ℝ≥0∞}

def Moves (G : Ground H) (U : Motion H) : Prop :=
  ∀ A : Set ℂ, IsOpen A → Bornology.IsBounded A → (∀ z ∈ closure A, 2-(1:ℝ)*z ≠ 0) →
    conjugate U (planeNet G.net A) = planeNet G.net (turn '' A)

theorem Moves.side (p : Moves G U) (q : Lower.Source G τ ℱ) (ha : IsOpen A)
    (hA : ∀ z ∈ A, z.im ≠ 0) (h : MapsTo turn A A) :
    conjugate U (𝓜 A) ≤ 𝓜 A := by
  let O (n : ℕ) := (A ∩ ball (0:ℂ) n) \ closedBall 2 (1/((n:ℝ)+1))
  have hm : Monotone O := by
    intro i j hij
    have hle : (i:ℝ) ≤ j := Nat.cast_le.mpr hij
    exact sdiff_subset_sdiff (inter_subset_inter_right _ (ball_subset_ball hle))
      (closedBall_subset_closedBall (one_div_le_one_div_of_le (by positivity)
        (add_le_add_left hle _)))
  have ho (n) : IsOpen (O n) := (ha.inter isOpen_ball).sdiff isClosed_closedBall
  have hi (n) : O n ⊆ A := sdiff_subset.trans inter_subset_left
  have he : A = ⋃ n, O n := by
    refine Subset.antisymm ?_ (iUnion_subset hi)
    intro z hz
    have hn : z ≠ 2 := fun h => hA z hz (by rw [h]; norm_num)
    have hd := dist_pos.mpr hn
    obtain ⟨n,hn⟩ := exists_nat_gt (max ‖z‖ (1/dist z 2))
    obtain ⟨hl,hu⟩ := max_lt_iff.mp hn
    refine mem_iUnion.mpr ⟨n,⟨hz,mem_ball_zero_iff.mpr hl⟩,?_⟩
    rw [mem_closedBall,not_le,div_lt_iff₀' (by positivity)]
    linarith only [(div_lt_iff₀ hd).mp hu,hd]
  rw [conjugate_le]
  conv_lhs => rw [he]
  refine planeNet_openLimit _ O hm ho _ fun n => ?_
  rw [← conjugate_le,p _ (ho n) (isBounded_ball.subset (sdiff_subset.trans inter_subset_right)) ?_]
  · exact q.planar.isotone (image_subset_iff.mpr fun z hz => h (hi n hz))
  intro z hz
  have hl : closure (O n) ⊆ {z | 1/((n:ℝ)+1) ≤ dist z (2:ℂ)} :=
    closure_minimal (fun z hz => (not_le.mp (mt mem_closedBall.mpr hz.2)).le)
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have ht : 1/((n:ℝ)+1) ≤ dist z (2:ℂ) := hl hz
  simp only [Complex.ofReal_one,one_mul,sub_ne_zero]
  exact (dist_pos.mp (lt_of_lt_of_le (by positivity) ht)).symm

theorem Moves.below (p : Moves G U) (q : Lower.Source G τ ℱ) :
    conjugate U (𝓜 (below 0)) = 𝓜 (below 0) := by
  refine le_antisymm (p.side q below_open (fun z hz => (show z.im < (0:ℝ) from hz).ne)
    (fun _ hz => turn_neg hz)) ?_
  have he := p.side q above_open (fun z hz => (show 0 < z.im from hz).ne')
    (fun _ hz => turn_pos hz)
  have hh := anti he
  rwa [conjugate_commutant,half_dual q.motion] at hh

theorem Rate.central {ξ : ℝ → H} {T : ℝ} (q : Lower.Source G τ ℱ)
    (v : Vacuum (ξ T)) (hg : Corner.Rotations G ξ) (hc : Tight c a) (hd : Tight d b)
    (p : Rate G (ξ T) (middle c a) (span c a h) (middle d b) (span d b h) (8*h) k) :
    Rate G (ξ T) c a d b h k := by
  obtain ⟨U,-,hfix,hU⟩ := Biarc.center_action hg 1
  have hm : Moves G U := hU
  intro A B ha hb hs hy
  have hx : InBand c a h A := fun _ hz => ⟨(hs hz).1,
    by rw [abs_of_pos (hs hz).2.1]; exact (hs hz).2.2⟩
  have ha' : IsOpen (turn '' A) := Biarc.center_open ha
    (fun z hz => hc.avoids hx z (subset_closure hz))
  have hb' : IsOpen (turn '' B) := Biarc.center_open hb
    (fun z hz => hd.avoids hy z (subset_closure hz))
  have hs' : turn '' A ⊆ box (middle c a) (span c a h) 0 (8*h) := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨hl,hu⟩ := hc.maps hx _ ⟨z,hz,rfl⟩
    exact ⟨hl,turn_pos (hs hz).2.1,(abs_lt.mp hu).2⟩
  have hi := p _ _ ha' hb' hs' (hd.maps hy)
  rw [← hm _ ha hx.bounded (hc.avoids hx),← hm _ hb hy.bounded (hd.avoids hy),
    ← hm.below q,← conjugate_join] at hi
  have he : U⁻¹ (ξ T) = ξ T := (congrArg U.symm (hfix T).symm).trans (U.symm_apply_apply _)
  simpa only [conjugate_inv] using hi.conjugate v.unit U⁻¹ he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
