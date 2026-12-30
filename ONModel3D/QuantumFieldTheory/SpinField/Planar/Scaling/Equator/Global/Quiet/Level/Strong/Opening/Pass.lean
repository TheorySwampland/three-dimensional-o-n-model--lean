module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Slit
public import UniqueCFT.Entropy.Planar.Diagonal.Hull
public import UniqueCFT.Entropy.Isolated.Open
import Mathlib.Tactic.Linarith

/-! Passage through the slit for arbitrary open measurements,
including measurements with unbounded support. Only one of the
two separated sides has to fit in the fixed compact chart. -/

public section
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

open Filter Metric
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)

local notation "𝓜" => planeNet G.net

variable [TopologicalSpace.SeparableSpace H]

theorem open_matrix (m : PlanarLocal M) (hg : UniqueCFT.Entropy.Isolated.OpenLimit M)
    (ho : IsOpen A) : Approximable (M A) := by
  let U (n : ℕ) := A ∩ ball (0:ℂ) n
  have hm : Monotone U := fun _ _ hl =>
    inter_subset_inter_right _ (ball_subset_ball (Nat.cast_le.mpr hl))
  have he : A = ⋃ n, U n := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ => inter_subset_left)
    intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
    exact mem_iUnion.mpr ⟨n,hz,mem_ball_zero_iff.mpr hn⟩
  refine approximable_of_limitHull (S := fun n => M (U n))
    (fun _ => m.matrix _ (ho.inter isOpen_ball) (isBounded_ball.subset inter_subset_right))
    (fun _ => m.isotone inter_subset_left) ?_
  refine (congrArg M he).le.trans (hg U hm (fun _ => ho.inter isOpen_ball) _ fun n => ?_)
  exact limitHull.eventual ((eventually_ge_atTop n).mono fun _ hl => m.isotone (hm hl))

omit [TopologicalSpace.SeparableSpace H] in
theorem gap_sides (s : Slit 𝓜 D T φ d K b w h) :
    Gap K b (west T φ w) (east T φ w) :=
  separated s.signed s.margin (fun z hz => s.near z hz.1 (show φ z < -w from hz.2).le)
    (fun _ hz => (show _ < -w from hz.2).le) (fun _ hz => (show w < _ from hz.2).le)

theorem Slit.through (s : Slit 𝓜 D T φ d K b w h)
    (m : Seamless 𝓜) (v : Vacuum x) (g : Vacuum G.vacuum) (he : Estimates x 𝓜 K b ε)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum) :
    chargeAt x (𝓜 D) (join (𝓜 D) (𝓜 (east (T \ closure D) φ w)))
      (𝓜 (west (T \ closure D) φ w)) ≤ ENNReal.ofReal ε +
      chargeAt x (𝓜 (exterior T)) (join (𝓜 (exterior T)) (𝓜 (center D φ w)))
        (𝓜 (T \ closure D)) := by
  let P := T \ closure D
  have hf := s.signed.continuous
  have hm := m.planar
  have hl := hm.matrix _ (west_open (w := w) s.opened hf)
    (s.bounded.subset inter_subset_left)
  have ht := hm.spatial_test (m.cover 1 one_pos) hc (center_open (w := w) s.opened hf)
    (s.bounded.subset inter_subset_left)
  have hA := open_matrix hm (planeNet_openLimit G.net) (east_open (w := w) s.opened_arms hf)
  have hB := open_matrix hm (planeNet_openLimit G.net) (west_open (w := w) s.opened_arms hf)
  have hP : 𝓜 P = join (𝓜 (east P φ w)) (𝓜 (west P φ w)) :=
    (congrArg 𝓜 s.arms.symm).trans (sides_net m s.opened_arms hf)
  have hU := sides_net (w := w) m s.opened hf
  have hK : join (𝓜 (east D φ w)) (𝓜 (east P φ w)) ≤ 𝓜 (east T φ w) :=
    join_le.mpr ⟨hm.isotone (inter_subset_inter_left _ s.subset),
      hm.isotone (inter_subset_inter_left _ sdiff_subset)⟩
  have hL : join (𝓜 (west D φ w)) (𝓜 (west P φ w)) ≤ 𝓜 (west T φ w) :=
    join_le.mpr ⟨hm.isotone (inter_subset_inter_left _ s.subset),
      hm.isotone (inter_subset_inter_left _ sdiff_subset)⟩
  have hkl := (hm.locality ((gap_sides s).disjoint s.strip.pos)).symm.mono hK hL
  have hi := separated_ordinary he hm v.unit s.strip.pos
    (west_open s.opened_total hf) (east_open s.opened_total hf) (gap_sides s) hL hK
  have hup := hm.locality (show Disjoint P D from Set.disjoint_left.mpr fun _ hp hd =>
    hp.2 (subset_closure hd))
  have hout := hm.locality (show Disjoint T (exterior T) from
    Set.disjoint_left.mpr fun _ ht he => he (subset_closure ht))
  have hcut := hm.locality (show Disjoint (sides D φ w) (center D φ w) from
    Set.disjoint_left.mpr fun z hu hv =>
      (show w < |φ z| from hu.2).not_ge (show |φ z| < w from hv.2).le)
  have hpu := hup.mono le_rfl (hm.isotone (show sides D φ w ⊆ D from inter_subset_left))
  have hpw := hup.mono le_rfl (hm.isotone (show center D φ w ⊆ D from inter_subset_left))
  have hpx := hout.mono (hm.isotone (show P ⊆ T from sdiff_subset)) le_rfl
  have hux := hout.mono (hm.isotone
    (show sides D φ w ⊆ T from inter_subset_left.trans s.subset)) le_rfl
  have hxw := hout.symm.mono le_rfl (hm.isotone
    (show center D φ w ⊆ T from inter_subset_left.trans s.subset))
  have he' := cap_le s.split le_rfl (s.cover m)
  rw [s.given m,hU,hP]
  rw [hP,hU] at hpu he'
  rw [hP] at hpw hpx
  rw [hU] at hcut hux
  exact split_bound v g hA hB hl ht hkl hpu hpw hpx hcut hux hxw he' hi

theorem Slit.charge (s : Slit 𝓜 D T φ d K b w h)
    (m : Seamless 𝓜) (v : Vacuum x) (g : Vacuum G.vacuum) (he : Estimates x 𝓜 K b ε)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (hε : 0 ≤ ε) (ha : A ⊆ east (T \ closure D) φ w) (hb : B ⊆ west (T \ closure D) φ w) :
    chargeAt x (𝓜 D) (join (𝓜 D) (𝓜 A)) (𝓜 B) ≤ ENNReal.ofReal (3*ε) +
      chargeAt x (𝓜 (exterior T)) (𝓜 (exterior (unread d (fun z => |φ z|) b w h)))
        (𝓜 (T \ closure D)) := by
  have hm := m.planar
  have h₁ := s.through m v g he hc
  have h₂ : chargeAt x (𝓜 (exterior T))
      (join (𝓜 (exterior T)) (𝓜 (center D φ w))) (𝓜 (T \ closure D)) ≤
      chargeAt x (𝓜 (exterior T)) (𝓜 (exterior (unread d (fun z => |φ z|) b w h)))
        (𝓜 (T \ closure D)) + ENNReal.ofReal (ε+ε) := by
    obtain ⟨X,Z,W₀,W₁,hg,hi,hc',hz⟩ := s.strip.aperture
    have hq := hm.locality (cut_apart s.strip)
    exact compare v hq (hq.mono (hm.isotone s.outside_le) le_rfl)
      (join_le.mpr ⟨hm.isotone s.outside_le,hm.isotone s.strip_le⟩)
      (he.comparison s.opened_arms (exterior_open _) (exterior_open _)
        s.first s.last hg hi hc' hz.symm.subset (hz.subset.trans subset_closure))
  have hd := hm.locality (show Disjoint D (west (T \ closure D) φ w) from
    Set.disjoint_left.mpr fun _ hd hw => hw.1.2 (subset_closure hd))
  have hab := hm.locality (show Disjoint (east (T \ closure D) φ w) (west (T \ closure D) φ w)
    from Set.disjoint_left.mpr fun z ha hb =>
      (show w < φ z from ha.2).not_ge (by
        linarith only [s.strip.pos,s.margin,show φ z < -w from hb.2]))
  refine (chargeAt_mono _ _ _ (hm.isotone hb)).trans
    ((chargeAt_le_of_interval v.unit le_rfl (join_mono le_rfl (hm.isotone ha)) hd
      (hd.join_left hab)).trans (h₁.trans ((add_le_add le_rfl h₂).trans ?_)))
  rw [add_comm _ (ENNReal.ofReal (ε+ε)),← add_assoc,← ENNReal.ofReal_add hε (add_nonneg hε hε),
    show ε + (ε+ε) = 3*ε by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening
