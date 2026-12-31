module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Pivot.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Pivot.Mask
public import UniqueCFT.Conformal.WordVacuum

/-! Split the last conditioning interval at the reference floor and pay its two circular displays. -/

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

open Strong.Opening (frameCharge union_net)
open Strong.Hinge (Paid)
open Tent (outer)
open Loop.Time

variable {τ : ℕ → ℝ} {V : Filter Light.Index} {D X J A B Y : Set ℂ}

theorem reverse_charge [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ V) (v : Vacuum (ξ T)) (c : Chip 𝓜 D X F J A)
    (ht : (spatialGain G.vacuum).test (𝓜 (D ∩ A))) :
    chargeAt (ξ T) (𝓜 ((D ∩ F) \ closure A)) (𝓜 (D ∩ F)) (𝓜 F).commutant ≤
      frameCharge (ξ T) 𝓜 X J (D ∩ A) := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hz := q.planar.locality (show Disjoint ((D ∩ F) \ closure A) (D ∩ A) from
    disjoint_left.mpr fun _ h h' => h.2 (subset_closure h'.2))
  have hn : Apart (𝓜 F).commutant (𝓜 (D ∩ A)) := anti (q.planar.isotone (c.inside.trans c.nested))
  have ha : Apart (𝓜 ((D ∩ F) \ closure A)) (𝓜 F).commutant := by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact q.planar.isotone (sdiff_subset.trans inter_subset_right)
  refine le_trans (Tip.Covers.bound ?_ v ha)
    (c.reverse q v (UniqueCFT.Entropy.PulseWord.Algebra.vacuum q.unit) ht)
  refine ⟨spatial_approximable ht,hz.join_left hn,𝓜 ((D ∩ F) \ closure A),
    le_rfl,le_rfl,?_,le_rfl⟩
  have hi := Strong.Hinge.divide m (c.side.inter c.large) c.hole c.cut
  rw [join_comm] at hi
  exact hi.trans (join_mono le_rfl (q.planar.isotone (fun _ h => ⟨h.1.1,h.2⟩)))

theorem divided [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ V) (v : Vacuum (ξ T)) (c : Chip 𝓜 D X F J A)
    (ht : (spatialGain G.vacuum).test (𝓜 (D ∩ A))) (he : Approximable (𝓜 F).commutant)
    (hb : IsOpen B) (hy : IsOpen Y) (hi : Y ⊆ F) (hd : Disjoint B Y)
    (hl : (D ∩ F) \ closure A ⊆ B ∩ F) (hf : Bornology.IsBounded F) :
    frameCharge (ξ T) 𝓜 B F Y ≤ frameCharge (ξ T) 𝓜 X J (D ∩ A) +
      frameCharge (ξ T) 𝓜 D F (((D ∩ F) ∪ ((B ∩ F) ∪ Y)) \ closure (D ∩ F)) := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  let U := (D ∩ F) ∪ ((B ∩ F) ∪ Y)
  have hU : IsOpen U := (c.side.inter c.large).union ((hb.inter c.large).union hy)
  have hf' : U ⊆ F := union_subset inter_subset_right (union_subset inter_subset_right hi)
  have ha : Apart (𝓜 U) (𝓜 F).commutant := by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact q.planar.isotone hf'
  have hc : Tip.Covers (𝓜 (B ∩ F)) (join (𝓜 (B ∩ F)) (𝓜 F).commutant)
      (𝓜 Y) (𝓜 ((D ∩ F) \ closure A)) (𝓜 U) (𝓜 F).commutant := by
    refine ⟨he,ha,𝓜 (B ∩ F),q.planar.isotone hl,le_rfl,le_rfl,?_⟩
    rw [← union_net m (hb.inter c.large) hy]
    exact q.planar.isotone subset_union_right
  refine (hc.bound v (q.planar.locality (hd.mono_left inter_subset_left))).trans
    ((chargeAt_subadditive v.unit ha (q.planar.isotone sdiff_subset)
      (q.planar.isotone subset_union_left)).trans (add_le_add (reverse_charge q v c ht) ?_))
  have hh := frame_control m v (c.side.inter c.large) hU c.large subset_union_left
    (rim_inter m c.seam c.big) c.big ha le_rfl hf (sdiff_subset.trans hf')
  rw [frameCharge,inter_assoc,inter_self] at hh
  exact hh

theorem toll_face (hp : Toll (ξ T) 𝓜 a b L t u v) (e : Bool) :
    Paid (ξ T) 𝓜 t (Tent.width L) (sign e b) v := by
  cases e
  · exact hp.2.2.2.2.2
  exact hp.2.2.2.2.1

theorem cyclic (q : Lower.Source G τ V) (hc : Corner.Circles G)
    (U : Set ℂ) (ho : IsOpen U) (hu : U.Nonempty) : Cyclic (𝓜 U) G.vacuum := by
  obtain ⟨z,hz⟩ := hu
  obtain ⟨a,ha,hi⟩ := Metric.isOpen_iff.mp ho z hz
  obtain ⟨ht,-⟩ := hc z a ha
  exact (show Cyclic (𝓜 (ball z a)) G.vacuum from ht.1).mono (q.planar.isotone hi)

theorem payment [TopologicalSpace.SeparableSpace H] (s : Wing.Setting G ξ T C) (q : Lower.Source G τ V) (g : Data f k a b h L)
    (ht : ‖k.normal-f.normal‖ ≤ h/10^8) (hl : t ∈ Icc (10^16*L) Tent.arm)
    (hp : Toll (ξ T) 𝓜 a b L t u v) (e : Bool)
    (hi : stereo ⁻¹' slit (patch f k a b L) f b (depth h) ⊆ ball 0 outer) :
    frameCharge (ξ T) 𝓜 (stereo ⁻¹' core e (patch f k a b L) (clip e f b (depth h)))
      (ball 0 outer) (stereo ⁻¹' slit (patch f k a b L) f b (depth h)) ≤
        ENNReal.ofReal v + ENNReal.ofReal v := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have c := hole_chip g m s.rotations e
  have hx := exterior_matrix m s.circles q.unit (show IsOpen (ball (0:ℂ) outer) from isOpen_ball)
    isBounded_ball ⟨0,mem_ball_self (by norm_num [outer])⟩
  have hj := q.planar.spatial_test (q.circles 1 one_pos) (cyclic q s.circles)
    (c.side.inter c.hole) (c.bounded.subset c.inside)
  refine (divided q s.vacuum c hj hx ((core_open _ _ _).preimage stereo_continuous)
    ((slit_open _ _ _ _).preimage stereo_continuous) hi ((away _ _ _ _ _).preimage stereo)
    (reduced g ht e) isBounded_ball).trans (add_le_add ?_ ?_)
  · exact (toll_face hp (!e)).apply (hole_display g hl e) (by rw [foot_eq])
  let U := (foot e f b ∩ ball 0 outer) ∪ gain e f k a b h L
  have hU : IsOpen U := (c.side.inter c.large).union
    ((((core_open _ _ _).preimage stereo_continuous).inter c.large).union
      ((slit_open _ _ _ _).preimage stereo_continuous))
  have hu (z : ℂ) (hz : z ∈ U \ closure (foot e f b ∩ ball 0 outer)) :
      z ∈ gain e f k a b h L ∧ z ∉ foot e f b := by
    have hf : U ⊆ ball 0 outer :=
      union_subset inter_subset_right (union_subset inter_subset_right hi)
    exact ⟨hz.1.resolve_left (fun h => hz.2 (subset_closure h)),
      fun h => hz.2 (subset_closure ⟨h,hf hz.1⟩)⟩
  refine (toll_face hp e).apply (f := orient e f)
    ⟨anchor g _,c.large,?_,hU.sdiff isClosed_closure,?_,?_⟩ (by rw [foot_eq])
  · rw [orient_disk]
    exact (arc_room g hl.2).trans c.nested
  · rw [orient_disk]
    exact fun z hz => (added g ht hl.1 (hu z hz).1 (hu z hz).2).1
  intro z hz
  rw [orient_score]
  exact ⟨(added g ht hl.1 (hu z hz).1 (hu z hz).2).2,le_of_not_gt
    (fun h => (hu z hz).2 (mem_foot.mpr h))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar
end
