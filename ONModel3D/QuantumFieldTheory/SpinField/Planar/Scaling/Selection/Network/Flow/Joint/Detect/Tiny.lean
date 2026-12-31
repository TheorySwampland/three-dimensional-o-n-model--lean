module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Couple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Ratio

/-! Read legal words of arbitrary breadth through the period chart.
Any separated list of points can be equipped with arbitrarily fine
common units on that same lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect

open Letter.Period.Magnetic.Short
open Critical (Spacing)
open Filter
open scoped Topology

variable {κ J K : Type} {H : Frame κ}
    [CommRing J] [Algebra ℝ J] [CommRing K] [Algebra ℝ K]
    {L : Mark.Space J →ₗ[J] J} {φ ψ : J →ₐ[ℝ] K}

def reads (φ ψ : J →ₐ[ℝ] K) (L : Mark.Space J →ₗ[J] J) (H : Frame κ) :=
  ∀ w : Family, w.1 ≠ 0 → Plain w → Legal H.protect H.ratio.val w.2 → H.Tuned w →
    φ (Mark.moment L w) = ψ (Mark.moment L w)

theorem normalize (hs : Mark.Similar L)
    (h : ∀ t : H.Tone, Plain t.val.val →
      φ (Mark.moment L t.val.val) = ψ (Mark.moment L t.val.val)) :
    reads φ ψ L H := by
  intro w hn hp hl ht
  let p := -period H.ratio.val H.period w
  let d := step H.period H.period_pos p
  let t : H.Tone := ⟨⟨Slot.shrinkBy d w,(legal_scale d w.2).mpr hl,
      shrink_breadth H.ratio_ge H.period_gt hn⟩,Slot.tuned_shrink H (p := p) rfl ht⟩
  have he : Mark.moment L (Slot.shrinkBy d w) = Mark.moment L w := by
    rw [← Free.Fields.placed_shrink hp]
    have hh := hs (0,d) (Mark.word J w)
    rw [Mark.affine_product] at hh
    exact hh
  rw [← he]
  exact h t (Mark.plain_scale d hp)

theorem fine (H : Frame κ) : Tendsto (fun n => (H.finer n).val) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt H.period_gt)

theorem lattice (H : Frame κ) (n : ℕ) : (H.finer n).val = H.period^(-(n:ℤ)) := by
  rw [zpow_neg,zpow_natCast]
  rfl

def tiny (w : Family) (d : Spacing) : Family :=
  ⟨w.1,fun i => .inl ((w.2 i).center,d,(w.2 i).pin.2.2)⟩

theorem tiny_legal (H : Frame κ) {w : Family} (hp : Function.Injective (locations w)) :
    ∀ᶠ n in atTop, Legal H.protect H.ratio.val (tiny w (H.finer n)).2 := by
  have ht : Tendsto (fun n => H.protect * (H.finer n).val + H.protect * (H.finer n).val)
      atTop (𝓝 0) := by
    have ht := (fine H).const_mul H.protect
    simpa only [mul_zero,add_zero] using ht.add ht
  change ∀ᶠ n in atTop, ∀ i j : Fin w.1, i ≠ j →
    Flow.Free H.protect H.ratio.val ((tiny w (H.finer n)).2 i) ((tiny w (H.finer n)).2 j)
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact .of_forall fun _ hh => absurd h hh
  exact (ht.eventually_lt_const (Stress.Geometry.radius_pos (sub_ne_zero.mpr (hp.ne h)))).mono
    fun _ hh _ => Or.inl hh

theorem reads.tiny_equal (h : reads φ ψ L H) {w : Family} (hn : w.1 ≠ 0)
    (hp : Function.Injective (locations w)) :
    ∃ n : ℕ, φ (Mark.moment L (tiny w (H.finer n))) = ψ (Mark.moment L (tiny w (H.finer n))) := by
  obtain ⟨n,hₙ⟩ := (tiny_legal H hp).exists
  exact ⟨n,h _ hn (fun _ => rfl) hₙ (fun _ => Slot.tuned_of_power H (lattice H n))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect
end
