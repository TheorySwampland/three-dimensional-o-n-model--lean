module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Pivot.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Pivot.Payment

/-! Choose either orientation of the same two shoulder stations and remove the common slit after expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar

open Set Metric Biarc Pivot
open Pivot.Join (patch Data)
open scoped RealInnerProductSpace

variable {f k : Frame} {a b h L r : ℝ} {y : Space} {z : ℂ} {e : Bool} {p : Patch} {s : Support}

open Refined.Cell (Seam rim_inter rim_union)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T C t u v : ℝ} {F N U : Set ℂ}

local notation "𝓜" => planeNet G.net

open Tent (chip outer angle)
open Loop.Time
variable {τ : ℕ → ℝ} {V : Filter Light.Index}

theorem route (g : Data f k a b h L) (m : Seamless 𝓜)
    (hp : Toll (ξ T) 𝓜 a b L t u v) (e : Bool) (C : ℝ) (hF : F ⊆ ball 0 (2*outer)) :
    Expansion (ξ T) 𝓜 C (side e (patch f k a b L)) (screen (patch f k a b L) f k a b h)
      (f.disk (2*L)) F (cost h L C u + cost h L C u) := by
  obtain ⟨i,j,w⟩ := g.stations (observation (p := patch f k a b L))
  have hl : angle ∈ Icc (0:ℝ) (1/10^16) := by constructor <;> norm_num [angle]
  have hg : 0 < (chip L)^4 := pow_pos (div_pos g.size.1 (by norm_num)) _
  have hj := hF.trans (contains_pole w.pole (show 3*outer ≤ 4*outer by norm_num [outer]))
  cases e
  · exact ⟨opposite i,opposite j,L,4*outer,angle,chip L,(chip L)^4,-a,-b,
      Join.turn h L,Join.turn h L,u,u,w.relay.opposed_frames,
      fun _ => w.first.inverse m hl (tilt g) hg (tip g) hp.1,
      fun _ => w.last.inverse m hl (tilt g) hg (tip g) hp.2.2.1,
      w.inner,hj,le_rfl⟩
  exact ⟨i,j,L,4*outer,angle,chip L,(chip L)^4,a,b,
    Join.turn h L,Join.turn h L,u,u,w.relay,
    fun _ => w.first.direct m hl (tilt g) hg (tip g) hp.2.1,
    fun _ => w.last.direct m hl (tilt g) hg (tip g) hp.2.2.2.1,
    w.inner,hj,le_rfl⟩

theorem expanded [TopologicalSpace.SeparableSpace H] (s : Wing.Setting G ξ T C)
    (q : Lower.Source G τ V) (g : Data f k a b h L) (ht : ‖k.normal-f.normal‖ ≤ h/10^8)
    (hp : Toll (ξ T) 𝓜 a b L t u v) (e : Bool) (ho : IsOpen F) (hF : F ⊆ ball 0 (2*outer)) :
    chargeAt (ξ T)
      (𝓜 ((stereo ⁻¹' core e (patch f k a b L) (clip e f b (depth h))) ∩ f.disk (2*L)))
      (𝓜 ((stereo ⁻¹' core e (patch f k a b L) (clip e f b (depth h))) ∩ F))
      (𝓜 (stereo ⁻¹' slit (patch f k a b L) f b (depth h))) ≤
        cost h L C u + cost h L C u := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have he := edge_seam m s.rotations g.upright (clip_upright g (depth_small g))
  have hh := (route g m hp e C hF).price q s.vacuum s.rotations s.line
    (cyclic q s.circles) s.pos s.uniform (side_open e _) screen_open
  rw [test_eq g ht,masked m he (f.disk_open _) e (side_open e _) (Subset.refl _)
    (included _ _ _),masked m he ho e (side_open e _) (Subset.refl _) (included _ _ _)] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar
end
