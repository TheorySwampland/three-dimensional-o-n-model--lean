module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Unit.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Continuity

/-! Probe convergence along any family of reciprocal meshes
determines the full box-unit law, all its mixed moments, and the
limiting factor between the units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Unit

open MeasureTheory Filter Critical NonGaussian Scaling
open scoped Topology
local notation "Ω" => SpinConfiguration 2

structure Reference (μ : FieldLaw 2) : Prop where
  tests : Calibrates μ
  finite : ∀ n (f : Fin n → SpinTest 2), Integrable (fun ω => ∏ i, ω (f i)) μ.toMeasure

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {c : Spacing} {l : Filter ℕ} {N : ℕ → ℕ}

theorem reference (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hμ : μ ∈ clusterLaws ν S p) :
    ∃ c : Spacing, Reference (μ.map (fun ω => c.val • ω)) := by
  obtain ⟨N,hn,ht,hl⟩ := Equator.Law.reciprocal_cluster hν hS hp hμ
  obtain ⟨_,d,_,_,hh,hd⟩ := factor_subseq hν hS hp hn ht hl
  exact ⟨d,hd,fun n f => (hh.2 n f).1⟩

def focus (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (p : RealTest) (μ : FieldLaw 2) :=
  atBot ⊓ comap (law ν S (probeUnit ν S p)) (𝓝 μ)

theorem focus_tendsto {a : ℕ → Spacing} (ha : Tendsto a l atBot)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) l (𝓝 μ)) :
    Tendsto a l (focus ν S p μ) :=
  tendsto_inf.mpr ⟨ha,tendsto_comap_iff.mpr hl⟩

theorem Reference.on_mesh (h : Reference (μ.map (fun ω => c.val • ω)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hn : ∀ j, 0 < N j) (ht : Tendsto N l atTop)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (reciprocal (N j) (hn j))) l (𝓝 μ)) :
    HasFieldLimit l (fun j => law ν S (normalization hν) (reciprocal (N j) (hn j)))
      (μ.map (fun ω => c.val • ω)) ∧
      Tendsto (fun j => factor hν S p (reciprocal (N j) (hn j))) l (𝓝 c.val) := by
  let a := fun j => reciprocal (N j) (hn j)
  let F := comap N atTop ⊓ comap a (focus ν S p μ)
  have : (focus ν S p μ).IsCountablyGenerated := Equator.Orbit.visit_countablyGenerated hν hS hp μ
  have : F.IsCountablyGenerated := by unfold F; infer_instance
  have ha : Tendsto a l atBot := by
    refine tendsto_atBot.mpr fun b => ?_
    have hv : Tendsto (fun j => (a j).val) l (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
    change ∀ᶠ j in l, (a j).val ≤ b.val
    exact hv.eventually_le_const b.property
  have hu : l ≤ F := le_inf (tendsto_iff_comap.mp ht)
    (tendsto_iff_comap.mp (focus_tendsto ha hl))
  have sub (k : ℕ → ℕ) (hk : Tendsto k atTop F) :
      ∃ r : ℕ → ℕ, Tendsto (fun j => factor hν S p (a (k (r j)))) atTop (𝓝 c.val) ∧
        HasFieldLimit atTop (fun j => law ν S (normalization hν) (a (k (r j))))
          (μ.map (fun ω => c.val • ω)) := by
    obtain ⟨hnk,hak⟩ := tendsto_inf.mp hk
    have h' := tendsto_comap_iff.mp (tendsto_inf.mp (tendsto_comap_iff.mp hak)).2
    obtain ⟨r,d,_,hd,hm,hb⟩ := factor_subseq hν hS hp (N := N ∘ k) (fun i => hn (k i))
      (tendsto_comap_iff.mp hnk) h'
    have he : d = c := Subtype.ext (Calibrates.unique hb h.tests d.property.le c.property.le)
    subst d
    exact ⟨r,hd,hm⟩
  refine ⟨⟨?_,fun n f => ⟨h.finite n f,fun _ => integrable_law ν hS _ _ n f,?_⟩⟩,?_⟩
  · refine Tendsto.mono_left (tendsto_of_subseq_tendsto fun k hk => ?_) hu
    obtain ⟨r,_,hm⟩ := sub k hk
    exact ⟨r,hm.1⟩
  · refine Tendsto.mono_left (tendsto_of_subseq_tendsto fun k hk => ?_) hu
    obtain ⟨r,_,hm⟩ := sub k hk
    exact ⟨r,(hm.2 n f).2.2⟩
  refine Tendsto.mono_left (tendsto_of_subseq_tendsto fun k hk => ?_) hu
  obtain ⟨r,hd,_⟩ := sub k hk
  exact ⟨r,hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Unit
end
