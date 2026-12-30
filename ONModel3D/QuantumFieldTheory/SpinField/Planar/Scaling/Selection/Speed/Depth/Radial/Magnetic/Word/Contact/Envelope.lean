module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Derive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Locate

/-! Use the strict margin in width for the two target tables. The
next-visit estimate only needs the global price of the actual readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Filter Asymptotics Meet Meet.Weight Network Real
open scoped Topology

variable {κ X : Type} {F : Flow.Frame κ} {l g : Filter ℕ} {w J : ℕ → ℝ}
    {β γ : ℝ} {r : ℕ → F.Tone → ℝ} {z : ℕ → Table.Map F.Tone}

theorem room (hw : PositiveScale l w) (hJ : ∀ᶠ s in l, 0 ≤ J s) (hj : window w =o[l] J) :
    Room l w (Meet.Weight.threshold w J) (actual w J) := by
  obtain ⟨h₁,h₂,_⟩ := separation hw hJ hj
  exact Room.of_little hw h₁ h₂ (.of_forall fun _ => sqrt_nonneg _)

theorem shifted (hw : PositiveScale g w) (hJ : Common g w J) (hl : l ≤ g) :
    Tendsto (fun i : ℕ => i+1) l g := by
  have ht := (Residue.Depth.room_limit hw (room hw hJ.nonneg hJ.room)).2
  refine Tendsto.mono_left (hJ.moves hw (L := 1) ?_) hl
  filter_upwards [ht.eventually_ge_atTop 1] with i hi
  simpa [Nat.dist] using (Nat.one_le_cast (α := ℝ)).mpr hi

theorem next_decay (hw : PositiveScale g w) (hJ : Common g w J) (hl : l ≤ g)
    (hz : Layer.Records g F β (Meet.Weight.threshold w J) r z) (hβ : 0 < β)
    (h : ∀ᶠ i in g, ∀ t, F.size t ≤ Meet.Weight.threshold w J i → |r i t| ≤ Layer.load F 0 t) :
    Decay l (Layer.chart F) (fun i => z (i+1)) := by
  refine ⟨β,hβ,1,zero_le_one,?_⟩
  filter_upwards [(shifted hw hJ hl).eventually (h.and (hz.active.and hz.zero))] with i hi t
  by_cases ht : F.size t ≤ Meet.Weight.threshold w J (i+1)
  · change ‖z (i+1) t‖ ≤ 1 * exp (-β * F.size t)
    simp only [hi.2.1 t ht,neg_mul]
    exact Layer.normalize_le (x := r (i+1) t) (t := t) (M := 1) (by rw [one_mul,Real.norm_eq_abs]; exact hi.1 t ht) β
  rw [hi.2.2 t (not_le.mp ht),norm_zero,one_mul]
  exact (exp_pos _).le

variable [NormedAddCommGroup X] {x : ℕ → X}
    {Z W : X → Table.Map F.Tone}

theorem wider (h : γ < β) (hW : ContinuousAt W 0)
    (he : ∀ᶠ y in 𝓝 0, Z y = F.widen γ β (W y))
    (hx : Tendsto x l (𝓝 0)) : Decay l (Layer.chart F) (Z ∘ x) := by
  have hh := (hW.tendsto.comp hx).norm.eventually_le_const (lt_add_one _)
  refine ⟨β-γ,sub_pos.mpr h,‖W 0‖+1,add_nonneg (norm_nonneg _) zero_le_one,?_⟩
  filter_upwards [hx.eventually he,hh] with i hi hu t
  change ‖Z (x i) t‖ ≤ (‖W 0‖+1) * exp (-(β-γ)*F.size t)
  simp only [hi,Flow.Frame.widen,Table.relax_apply_of_le _ _ _ h.le]
  rw [norm_mul,
    Real.norm_of_nonneg (exp_pos _).le,mul_comm]
  exact mul_le_mul_of_nonneg_right ((Table.norm_eval_le _ t).trans hu) (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
