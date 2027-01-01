module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Allocation

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Operator


/-! Retain the inbound graph after any finite scalar subtraction on a fixed leg. Outbound continuation is a bounded functional on the actual graph space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link

open Network Network.Flow Module Finset
open Flow.Slot (Room Mass price point)
open Flow.Mark (Book Space gram panel)
open Flow.Mark.Book (Remote)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries
open QFTInfra.Foundation (Point)
open scoped Topology Classical

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {F : Network.Flow.Frame κ} {q γ : ℝ} {η : Wide}
    {n M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    {hn : n ≤ M} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}


local notation "Q" => Flow.Slot.Local F q
local notation "E" => Values n (Mass F q)


variable {h : Room F q η γ} (S : Sheet hn ψ h o y)

namespace Sheet


open Power (pure)
open Filter

variable {d : (Jet ℂ n)} {t : ℝ}

def layer (h : Room F q η γ) (d : (Jet ℂ n)) (k : ℕ) :=
  Radial.graded d k (Initial.Window.shrink h k)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem pure_span (b : (Jet ℂ n)) (x : Mass F q) :
    pure b x ∈ Submodule.span ℝ (Set.range (fun i : Index n => Pi.single i x : Index n → E)) := by
  have he : pure b x = ∑ i, component i b • (Pi.single i x : E) := by
    funext j
    simp [Power.pure,Finset.sum_apply,Pi.single_apply]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

theorem contact (hd : Jet.constant ℂ n d = (t:ℂ)) (ht : |t| < γ)
    (x : E) (v : Mass F q) (c : ℕ → (Jet ℂ n)) :
    ∃ w : E, ∀ O, Remote F O → ∀ (L : Dual ℝ (Jet ℂ n)) (b : ℝ),
      Tendsto (fun k => L (pair (S.probes O)
        ((∑ i ∈ Finset.range k, layer h d i x) - pure (c k) v))) atTop (𝓝 b) →
        L (pair (S.probes O) w) = b := by
  let T := S.operator hd ht
  let z k := T.total x k - pure (c k) v
  have hz (k : ℕ) : T.total x k - z k ∈
      Submodule.span ℝ (Set.range (fun i : Index n => Pi.single i v : Index n → E)) := by
    unfold z
    rw [sub_sub_cancel]
    exact pure_span _ _
  obtain ⟨w,hw⟩ := T.contact _ _ _ hz
  refine ⟨w,fun O ho L b hb => ?_⟩
  rw [← probe_apply]
  refine hw _ (S.external hd ht O ho L) b (hb.congr fun k => ?_)
  simp only [probe_apply,z,T,Radial.Operator.total,S.shrink hd ht,layer]

theorem far (hγ : 1 < γ) (L : E →L[ℝ] ℝ)
    (hL : ∀ v, (∀ O, Remote F O → pair (S.probes O) v = 0) → L v = 0) :
    ∃ V : E →L[ℝ] ℝ, ∀ x b, Tendsto (fun k =>
      ∑ i ∈ Finset.range k, L (layer h 1 i x)) atTop (𝓝 b) → V x = b := by
  have hd : Jet.constant ℂ n 1 = ((1:ℝ):ℂ) := by rw [map_one,Complex.ofReal_one]
  have ht : |(1:ℝ)| < γ := by rwa [abs_one]
  let T := S.operator hd ht
  have hm : L ∈ T.external :=
    T.mem_external.mpr fun v hv => hL v ((S.free hd ht v).mp hv)
  obtain ⟨V,hV⟩ := T.far hm
  refine ⟨V,fun x b hb => hV x b (hb.congr fun k => ?_)⟩
  simp only [T,Radial.Operator.total,S.shrink hd ht,map_sum,layer]

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link
end
