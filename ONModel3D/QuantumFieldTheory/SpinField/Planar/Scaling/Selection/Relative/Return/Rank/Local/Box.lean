module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Screen.Definition
import Mathlib.Tactic.Positivity

/-! The finite-shell auxiliary comparison with only a rectangular
truth record. The number of moving shells is zero. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy Filter
open NonGaussian
open Scaling.Equator.Window
open Ramp (truth Panel)
open Ramp.Shell
open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube mem_cube)

local notation "localLaw" => Recovery.Block.Screen.localLaw

private theorem below {a b : ℕ} (h : a ≤ b) (c : Site) :
    move c (box a) ⊆ move c (box b) :=
  map_subset_map.mpr ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ) h)

theorem box_information {ν : Ramp.Channel.State} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ (c : Site) (J P Q : Finset Site),
      J ⊆ move c (box (7*r)) →
      (∃ K : Finset (Site × Site), K.card ≤ 343 ∧ J = K.biUnion Layer.rect) →
      P ⊆ move c (box r) →
      Q ⊆ move c (box (7*r)) → Disjoint Q (move c (box (2*r))) →
      cmi (Ramp.White.H (localLaw c r) (boxSum ν r))
        (truth P) (truth J) (truth Q) ≤ C := by
  obtain ⟨o, _, _, _⟩ := Origin.choose hν zero_lt_one 1 2
  have hplan := Ramp.Budget.Plan.probes o.calibration Current.bounded_twist
    o.finiteCover o.positive.le o.old o.growth o.a o.mesh o.fine o.depth o.wide
    o.l (o.transits _) o.finite
  have hsetup := Problem.setup (K := 2) o.calibration o.d o.l 4 zero_le_two o.base
  have hRange := range_eventually o.power (show (1 : ℝ) ≤ 1 from le_rfl)
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨m, hmPlan, hmSetup, hmRange⟩ := (hplan.and (hsetup.and hRange)).exists
  refine ⟨max 1 (o.d.C * (2*m^o.l) + o.d.limit (m^o.l)),
    zero_lt_one.trans_le (le_max_left ..), ?_⟩
  filter_upwards [hmSetup, eventually_ge_atTop 1] with r hrSetup hr c J P Q hJ hRect hP hQ hOut
  let g : Problem 0 1 1 m r :=
    { y := c
      σ := PhaseDiagram.XY.aligned
      q := 1
      unit := Or.inl rfl
      L := m
      lower := le_rfl
      upper := by simpa only [one_mul] using hmRange.base
      P := P
      Q := Q
      J := J
      S := ∅
      pin := by simpa only [one_mul] using hP
      out := hOut.mono_right (below (Nat.floor_le_of_le (by
        rw [one_mul, Nat.cast_mul, Nat.cast_ofNat]
        linarith [Nat.cast_nonneg (α := ℝ) r])) c)
      qin := hQ
      jin := hJ
      rect := hRect
      sin := empty_subset _
      a := fun i => Fin.elim0 i
      b := fun i => Fin.elim0 i
      d := fun _ i => Fin.elim0 i
      Y := fun _ => ⟨∅, 0⟩
      layout := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i⟩
      motion := ⟨fun _ _ => rfl, fun _ _ _ h => (notMem_empty _ h).elim,
        fun _ _ i => Fin.elim0 i, fun _ _ i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun _ _ i => Fin.elim0 i⟩ }
  have hs := hrSetup g hmRange (hmPlan g hr hmRange)
  have hw : Ramp.ball g.y g.R 2 = move c (box (2*r)) := by
    change move c (box ⌊(2:ℝ) * (1*r : ℕ)⌋₊) = _
    rw [one_mul, show (2:ℝ) * (r:ℝ) = ((2*r : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
  let G : Ramp.Gap g.y g.R ∅ :=
    ⟨1,2,le_rfl,by norm_num,le_rfl,P,Q,g.P_inside,hw ▸ hOut,by simp,by simp⟩
  let u : Fin 0 → ℝ := fun i => Fin.elim0 i
  have hu : u ∈ cube (Fin 0) := mem_cube.mpr fun i => Fin.elim0 i
  have h := (hs.choose 0 hu G hQ (by change (1:ℝ)/8 ≤ 2-1; norm_num)).2
  rw [Ramp.Shell.Auxiliary.price] at h
  have hd : g.seen 0 u = truth J := by
    simp only [Problem.seen, Problem.panel, Panel.read, Problem.passed, show g.S = ∅ from rfl,
      filter_empty, image_empty, union_empty]
    rfl
  rw [hd] at h
  have he : g.μ = localLaw c r := rfl
  rw [he] at h
  have hsites : Ramp.sites (truth P ∪ truth J ∪ truth Q) ⊆ g.W := by
    rw [Ramp.sites_union, Ramp.sites_union, Ramp.sites_truth, Ramp.sites_truth, Ramp.sites_truth]
    exact union_subset (union_subset (hP.trans (below (by omega) c)) hJ) hQ
  have hEq : cmi (Ramp.White.H (localLaw c r) (boxSum ν r))
      (truth P) (truth J) (truth Q) =
      cmi (Ramp.Shell.H (localLaw c r) (boxSum ν r) g.W)
        (truth P) (truth J) (truth Q) := by
    have e (A : Finset Ramp.Label) (hA : A ⊆ truth P ∪ truth J ∪ truth Q) :=
      Ramp.Shell.H_of_subset (localLaw c r) (boxSum ν r) ((image_mono _ hA).trans hsites)
    simp only [cmi]
    rw [e _ (subset_union_left), e (truth J ∪ truth Q) (by grind),
      e (truth P ∪ truth J ∪ truth Q) (Subset.refl _), e (truth J) (by grind)]
  exact (hEq.trans_le h).trans (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
