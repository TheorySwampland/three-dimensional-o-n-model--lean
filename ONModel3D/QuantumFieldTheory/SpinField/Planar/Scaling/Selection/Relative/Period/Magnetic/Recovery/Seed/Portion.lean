module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Empty

/-! Evaluate the lattice sum on the empty cell and on the exterior strip about a fixed lattice site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open Recovery.Local (Window Margin)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open Flow.Slot (scale Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local.Point (pointMap pointMap_apply)
open Recovery.Local.Grid (selected point)
open Mark.Book (Remote)

variable {η : Wide} {γ : ℝ} {j : ℕ} {r : Room F q η γ}
    {P : Probes n F q} {Q : Probes n F u} {R : Family → Jet ℂ n}
    {V I : Values n (Mass F q)}
    {A : ℕ → Values n (Mass F q) →L[ℝ] Values n (Mass F q)}
    {h₀ : 0 ≤ q} {h : Window F q u k S a}

open Filter
open Cylinder (extent)

variable {B : Type} [Fintype B] (U : Values n (B → Mass F q)) (D : Finset Site)
    (H : (↥D → B) → Jet ℂ n) {p t : ℕ}



open Recovery.Local (letter)
open Recovery.Local.Grid (regular_cube regular_strip)

theorem small_letters {x : ℕ → Values n (B → Mass F u)}
    (h : ∀ b, Small (kernel Q) (fun d => letter (x d) b)) :
    Small (letterKernel Q) x := by
  choose y hs hv using h
  refine ⟨fun d i b => y b d i,?_,fun d => mem_letterKernel.mpr fun b => hv b d⟩
  have hl := summable_sum (s := Finset.univ) (fun b _ => hs b)
  refine Summable.of_nonneg_of_le (fun d => norm_nonneg _) (fun d => ?_) hl
  have h₀ : 0 ≤ ∑ b, ‖y b d‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg h₀).mpr fun i =>
    (pi_norm_le_iff_of_nonneg h₀).mpr fun b => ?_
  exact (norm_le_pi_norm (y b d) i).trans (Finset.single_le_sum
    (fun a _ => norm_nonneg (y a d)) (Finset.mem_univ b))

variable {U D H} (e : Samples U D H r p t a b Q V) (ha : Aperture F q v u s b a)

include e in
theorem Samples.total :
    Small (kernel Q)
      (fun d => slab U D H r p t ha.margin.blank.window Fin.elim0 b d -
        ha.margin.total η r.fit.one r.upper V) :=
  e _ (regular_cube (ha.margin.positive.trans ha.margin.inner)) ha.blank Fin.elim0

variable (hu : u < 1/2) (hs : s ≤ 1) (w : Letter.Pattern B) (i : Site)

def portion (r : Room F q η γ) (U : Values n (B → Mass F q))
    (D : Finset Site) (H : (↥D → B) → Jet ℂ n) (p t d : ℕ) :=
  slab U D H r p t (ha.margin.stripWindow hu hs w i)
    (fun j => letter U (w.2 (w.1.equivFin.symm j))) b d

include e in
theorem Samples.strip : Small (kernel Q)
    (fun d => portion ha hu hs w i r U D H p t d -
      ha.margin.cell hu hs η r.fit.one V U w i) :=
  e _ (regular_strip (ha.margin.positive.trans ha.margin.inner) w.1 i)
    (ha.strip hu hs w i) (fun j => letter U (w.2 (w.1.equivFin.symm j)))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (o : F.Tables) {x : (ι → ℝ) → Table.Map F.Tone}

theorem strip_limit (hx : AnalyticAt ℝ x 0)
    (e : Samples U D H r p t a b (exteriorRead hn ψ r.fit.one hu η o x) V)
    (L : Module.Dual ℝ (Jet ℂ n)) :
    Tendsto (fun d => L (Local.read (portion ha hu hs w i r U D H p t d)
      (Local.openTest hn ψ r.fit.one hu η o x))) atTop
        (𝓝 (ha.margin.gapRead hu hs η r.fit.one V U w
          (Local.openTest hn ψ r.fit.one hu η o x) L i)) := by
  let P := exteriorRead hn ψ r.fit.one hu η o x
  let W := Recovery.probe (P Placement.empty) L
  have he (v : Values n (Mass F u)) : W v = L (Local.read v
      (Local.openTest hn ψ r.fit.one hu η o x)) := by
    rw [show W = _ from (rfl : W = Recovery.probe (P Placement.empty) L),Recovery.probe_apply]
    exact congrArg L (Full.read_empty r.fit.one hu η o hn ψ hx v)
  have ht := (e.strip ha hu hs w i).limit W (fun y hy => by
    rw [show W = _ from (rfl : W = Recovery.probe (P Placement.empty) L),Recovery.probe_apply,
      mem_kernel.mp hy _ (Full.exterior_empty F u),map_zero])
  have hi := ht.add_const (W (ha.margin.cell hu hs η r.fit.one V U w i))
  simp only [map_sub,sub_add_cancel,zero_add] at hi
  simp only [he] at hi
  exact hi


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
