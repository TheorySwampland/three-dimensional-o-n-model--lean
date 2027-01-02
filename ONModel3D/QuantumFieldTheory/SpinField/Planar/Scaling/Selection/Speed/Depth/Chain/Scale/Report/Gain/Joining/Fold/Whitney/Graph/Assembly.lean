module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Graph.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Cut.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Both
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass the word comparison to the unweighted magnetic graph. First choose the coefficient multiplying the graph cutoff, then the order, and only then the absolute lower depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Gate

open Filter Finset Real WordJet PowerSeries
open Meet.Graph (Entries)
open Cut.Wall (feeAt fee_ge_one cost)
open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable Margin)
open Contact (Words Initial Controlled Valid Realization fill wall form code)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {L j k : ℕ} {H K M ε δ c K' : ℝ} {p : Read.Budget k}
    {r r' : Realization b t} {f g : Words t → Direction}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F₀ : ℕ → ℕ → List Signal.Mark → X → Direction}
    {R : ℕ → F.Tone → ℝ} {x x' : X}
    {w P : ℕ → ℝ} {d : ℕ → X} {N : ℕ → ℕ} {l : Filter ℕ}
    {s D : ℕ} {C₀ C₁ V σ α : ℝ}

local notation "P₀" => Contact.probe b F₀
local notation "G" => Short.read b.unit b.base b.left b.right F₀

open Meet (PositiveScale window depth)


set_option maxHeartbeats 2400000 in
theorem assemble (hw : PositiveScale l w) (ht : Tendsto (· + 1) l l)
    (h₀ : Meet.Weight.Room l w P N) (h₁ : Meet.Weight.Room l w (P ∘ (· + 1)) (N ∘ (· + 1)))
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hm : Margin ε b.inner b.outer)
    (ho : Contact.Ordinary l F b P N F₀ R ε C₀ K c)
    (hp : ∀ s j w, Arm.Graded (F₀ s j w))
    (hσ : 0 < σ) (hK' : 1 ≤ K') (hb : Mark.Both l w d F b F₀ ε σ K') :
    Graphs l w d F G := by
  obtain ⟨L,H,hbound⟩ := Cut.scheme_bound b.base b.inner b.outer
  have hscheme (t : F.Tone) : (b.scheme (form t)).Bounded L H := hbound _
  obtain ⟨C₁,hC,hr⟩ := ho.room hA hB hm L H
  have hK₂ : 1 ≤ 3*limit κ L H K K' := one_le_mul_of_one_le_of_one_le
    (by norm_num) (limit_one ..)
  obtain ⟨V,hV,hpaid⟩ := Contact.paid b.base b.inner b.outer (one_lt_two.trans_le hA) hB hK₂
  intro B M₀
  filter_upwards [hb B,Meet.Weight.valid hr.one hw B,allowance hw hσ hV B M₀,
    eventually_ge_atTop 1] with D hboth hvalid hallow hD
  intro W hW
  filter_upwards [hboth W hW] with k hh
  obtain ⟨M,hM,hh'⟩ := ho.price k _ (exponent_pos (Read.slope_pos D) k)
  have hfit := (Read.depth_top hw hD).eventually
    (fits κ L H K M (Read.slope_pos D) k)
  filter_upwards [hh,hh',ht.eventually hh',ho.physical,ht.eventually ho.physical,
    hvalid,hallow,hfit,h₀.graphs B,h₁.graphs B,h₀.interior D,h₁.interior D]
    with s hs hsize hsize' hphys hphys' hstart hpay hfits hP hP' hN hN'
  intro t ht₀ y hy
  let j := depth w D s
  obtain ⟨p,x,x',hx,hx',he,he',hp₀,hp₁,hcompare⟩ := hs t ht₀ y hy
  have hj := hstart _ ht₀
  have hl := (Layer.later (F.size_nonneg t) hC).trans hj
  have hn : j ∈ Icc (Meet.Weight.start C₀ (F.size t)) (N s) := mem_Icc.mpr ⟨hl,hN⟩
  have hn' : j ∈ Icc (Meet.Weight.start C₀ (F.size t)) (N (s+1)) := mem_Icc.mpr ⟨hl,hN'⟩
  obtain ⟨r,_,hi⟩ := hphys t (ht₀.trans hP)
  obtain ⟨r',_,hi'⟩ := hphys' t (ht₀.trans hP')
  have he₀ := zero_le_one.trans hM
  have hf := read hp (hfits p hp₀) ho.size (mul_nonneg he₀ (exp_pos _).le)
    (hscheme t) hK' (exp_pos _).le (hr.small t j hj) (hi j hn x hx) (hi' j hn' x' hx')
    (hsize t (ht₀.trans hP) j hn x hx) (hsize' t (ht₀.trans hP') j hn' x' hx')
    hcompare (hr.valid t j hj) (hpaid t)
  rw [he,he',hp₁] at hf
  exact hf.trans (hpay _ ht₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Gate
end
