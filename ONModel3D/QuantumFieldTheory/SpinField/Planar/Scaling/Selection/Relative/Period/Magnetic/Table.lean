module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Emission

/-! The normalized network derivatives yield an analytic table on
the original measurable labels. Its restriction to stationary arcs
recovers each prescribed formal entry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Chart Set Filter Module
open Network.Flow (Response)
open scoped Topology

variable {Ω G E : Type} [MeasurableSpace Ω] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {c : Ω → ℝ} {hc : ∀ ω, 0 ≤ c ω} {hm : Measurable c}
    {o : ℝ → Network.Table.Map Ω} {ρ K β : ℝ}
    (R : Response G c hc hm o 0 1 ρ K)
    {P : Network.Table.Map Ω → G →L[ℝ] E} {J : G ≃L[ℝ] E}
    {N : Network.Table.Map Ω → G →L[ℝ] G}

open Strip Selection.Scale
open UniqueCFT.Rigidity.Arc (complexSeries scalar)

variable {ι : Type} (b : Basis ι ℝ E) {Λ : Type} [MeasurableSpace Λ]
    {g : Network.Table.Map Ω → Network.Table.Map Λ}

/-- The whole word is an element of the real table space. -/
theorem entry_table (hg : AnalyticAt ℝ g (o β)) (w : List ι) :
    ∃ X : Network.Table.Map Λ, ∀ t, entry R b β J P g t w = (X t : ℂ) := by
  let V := state (directions (T := fun _ => Network.Table.Map Ω) (fun a => o (a*β))
    (Chart.response J (coordinate c hc hm β P) (field R β)) b) 1
  let x := o (1*β)
  have h : AnalyticAt ℝ g x := by simpa only [x,one_mul] using hg
  refine ⟨expand V w.length w.get (tensor g x),fun t => ?_⟩
  let L := Complex.ofRealCLM.comp (Network.Table.eval t)
  exact (Strip.commute V V id L.toLinearMap.toAddMonoidHom w.length w.get (tensor g x)
    (tensor (L ∘ g) x) (fun _ _ _ _ => rfl) (fun l => by
      rw [List.map_id]
      exact (tensor_target h L l).symm)).symm

theorem entry_measurable (hg : AnalyticAt ℝ g (o β)) (w : List ι) :
    Measurable fun t => entry R b β J P g t w := by
  obtain ⟨X,hX⟩ := entry_table (J := J) (P := P) R b hg w
  simp_rw [hX]
  exact Complex.continuous_ofReal.measurable.comp (Network.Table.measurable X)

variable [Fintype ι] [DecidableEq ι] [CompleteSpace G]
    {F : ι → MvPowerSeries ι ℝ} {p : Λ → MvPowerSeries ι ℝ}
    {α : Type} {O : Terminal.Observation ι α}

/-- The same drift cuts out the stationary jets for the period and
for the magnetic entries. No topology on the labels is required. -/
theorem table_extension (hβ : 0 < β) (hb : β ≤ 1)
    (hP : AnalyticAt ℝ P (o β)) (hJ : P (o β) = J.toContinuousLinearMap)
    (hg : AnalyticAt ℝ g (o β))
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (ho : Selection.Scale.OneLoss O) (hO : Discrete F O)
    (hj : Linear.JetReading (fun i => complexSeries ι (F i)) (reading (entry R b β J P g)))
    (hp : ∀ t, Extension.Agrees (fun i => complexSeries ι (F i)) (reading (entry R b β J P g))
      (some t,[]) (complexSeries ι (p t))) :
    ∃ Z : (ι → ℝ) → Network.Table.Map Λ, AnalyticAt ℝ Z 0 ∧ Z 0 = g (o β) ∧
      ∀ t, complexSeries ι (p t) - scalar (fun x => Z x t) ∈
        forceIdeal (fun i => complexSeries ι (F i)) := by
  let T := reading (entry R b β J P g)
  have hm (w : List ι) : Measurable fun t => T.seed (w.foldl T.shift (some t,[])) := by
    unfold T
    simp_rw [reading_append,List.nil_append]
    exact entry_measurable R b hg w
  obtain ⟨Z,hZ,h₀,hI⟩ := emit_table (bounded R b hβ hb hP hJ hg) hm hj hO hz hd ho.growth hp
  refine ⟨Z,hZ,Network.Table.ext fun t => Complex.ofReal_injective ?_,hI⟩
  exact (h₀ t).trans (entry_base R b t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
