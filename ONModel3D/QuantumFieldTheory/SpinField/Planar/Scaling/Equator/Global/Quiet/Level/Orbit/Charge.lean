module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Arc
import UniqueCFT.Entropy.Pulse.Transport
import UniqueCFT.Entropy.Isolated.Open

/-! A fixed exterior test suffices for the entire turn. The
complete half planes are transported by the physical axial action
without imposing a finite radius near the second pole. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Metric Loop.Time
open Strong.Hinge (Paid)
open Strong.Opening (open_matrix)
open Pivot (swing swing_open reserve reserve_open reserve_apart)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {R L Y W : Set ℂ} {t d g s b : ℝ}

local notation "𝓜" => planeNet G.net

theorem turn_charge (h : Disk.Rotation.Axial G ξ) (v : Vacuum (ξ T))
    (hl : IsOpen L) (ho : IsOpen R) (hy : IsOpen Y) (t : ℝ) :
    chargeAt (ξ T) (𝓜 L) (𝓜 R) (𝓜 Y) =
      chargeAt (ξ T) (𝓜 (swing L t)) (𝓜 (swing R t)) (𝓜 (swing Y t)) := by
  obtain ⟨u,_,hx,he⟩ := h (Circle.exp t) (Circle.norm_coe _)
  have hi (A : Set ℂ) (ha : IsOpen A) := (he A ha).trans (congrArg 𝓜 (Pivot.spin_image t A))
  rw [← chargeAt_fixed u v.unit (hx T) (𝓜 L) (𝓜 R) (𝓜 Y),hi L hl,hi R ho,hi Y hy]
  rfl

theorem Arc.charge [TopologicalSpace.SeparableSpace H] (p : Arc W L R Y d s)
    (q : Lower.Source G τ V) (v : Vacuum (ξ T)) (hr : Corner.Rotations G ξ)
    (hg : Disk.Great G ξ) (ha : Disk.Rotation.Axial G ξ)
    (hc : ∀ M, IsOpen M → Set.Nonempty M → Cyclic (𝓜 M) G.vacuum)
    (hl : IsOpen L) (ho : IsOpen R) (hy : IsOpen Y)
    (hw : IsOpen W) (hs : Seam 𝓜 (frontier W))
    (hsz : s ∈ Ioc (0:ℝ) (1/1000)) (hg' : 0 < g) (ht : 10000000*g ≤ s)
    (hp : Paid (ξ T) 𝓜 (s/2) (4*g) 0 b) :
    chargeAt (ξ T) (𝓜 L) (𝓜 R) (𝓜 Y) ≤
      ENNReal.ofReal (4*d/turn) *
        chargeAt (ξ T) (𝓜 ((bottom ∩ W) ∩ roof)) (𝓜 (roof ∩ W))
          (𝓜 (reserve W bottom roof (tips s g))) +
      (ENNReal.ofReal b + ENNReal.ofReal b) := by
  have h₁ : scene W 0 = (bottom ∩ W) ∩ roof := by rw [scene,Pivot.swing_zero]
  have h₂ : scene W turn = roof ∩ W := inter_eq_self_of_subset_left inter_subset_left
  have hm : MonotoneOn (fun t => 𝓜 (scene W t)) (Icc 0 turn) :=
    fun _ hi _ hj ht => q.planar.isotone (scene_mono W hi hj ht)
  have hd (u : ℝ) : scene W u ⊆ W ∩ roof := fun _ h => ⟨h.1.2,h.2⟩
  rw [← h₁,← h₂]
  refine Pivot.repeat_increment (P := fun t => 𝓜 (scene W t))
    (Z := 𝓜 (reserve W bottom roof (tips s g))) v p.time p.during hm
    (q.planar.locality (reserve_apart.mono_left (hd turn)))
    (open_matrix q.planar (planeNet_openLimit _) (reserve_open bottom_open)) ?_
  intro t ht'
  rw [turn_charge ha v hl ho hy t]
  have hpin : Pivot.Pin 0 t s g := ⟨by norm_num,time_short (p.active ht'),hsz,hg',ht⟩
  refine increment hpin q v hr hg hc (swing_open ho _) (swing_open hy _)
    (p.apart.preimage (Pivot.spin (-t))) (p.near_equal _) (p.far_equal _) (swing_far t p.near) ?_ hp hw hs
    (fun _ h => p.lower h) (p.aligned _ (p.active ht')) (p.prior ht') (p.cover ht')
    (p.late ht') (hd _) (p.paid ht')
  rw [J_swing_image]
  exact swing_far t p.far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
