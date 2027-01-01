module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Single

/-! At a restart, use the record cut at the next instant. Every graph
in the comparison lies under that moving cutoff even if the two
thresholds differ. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Asymptotics Filter Meet Network

variable {κ : Type} {F : Flow.Frame κ} {l g : Filter ℕ} {w J a : ℕ → ℝ}
    {β : ℝ} {R : ℕ → F.Tone → ℝ} {z : ℕ → Table.Map F.Tone}

theorem Layer.Records.following (hz : Layer.Records g F β (Weight.threshold w J) R z)
    (hw : PositiveScale g w) (hJ : Common g w J) (hn : (fun s => w (s+1)) =O[g] w)
    (hl : l ≤ g) (ho : window a =O[l] window w) (B : ℕ) :
    ∀ᶠ q : Contact.Label F.size a B in comap Contact.Label.time l,
      z (q.time+1) q.tone = (Layer.load F β q.tone)⁻¹ * R (q.time+1) q.tone := by
  have ht := Contact.shifted hw hJ hl
  have hh : window w =O[l] (window w ∘ fun s => s+1) := by
    apply IsBigO.of_bound 2
    filter_upwards [hw.large.filter_mono hl,(Fold.next_log hw hJ hn).filter_mono hl,
      ht.eventually hw.large] with s hs he hi
    rw [Real.norm_of_nonneg (zero_le_one.trans hs),Function.comp_apply,
      Real.norm_of_nonneg (zero_le_one.trans hi)]
    exact he
  have h₁ := (Weight.separation hw hJ.nonneg hJ.room).1.comp_tendsto ht
  have h₂ := ((ho.trans hh).trans_isLittleO h₁).const_mul_left (B:ℝ)
  have he : ∀ᶠ s in l, B * window a s ≤ Weight.threshold w J (s+1) := by
    filter_upwards [h₂.bound one_pos] with s hs
    rw [one_mul,Function.comp_apply,Real.norm_of_nonneg
      (show 0 ≤ Weight.threshold w J (s+1) from Real.sqrt_nonneg _)] at hs
    exact (le_abs_self _).trans hs
  filter_upwards [tendsto_comap.eventually (he.and (ht.eventually hz.active))] with q hq
  exact hq.2 _ (q.active.trans hq.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word
