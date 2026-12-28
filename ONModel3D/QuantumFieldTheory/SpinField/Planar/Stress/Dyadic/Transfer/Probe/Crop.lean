module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Price.Sum

/-! A doubled crop centered at an ordinary sensor nearest a physical
point. Both extra probes survive, even if the physical center itself
is one of the two probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh Scaling
open Mesh.Root (Nets)
open scoped Topology

variable {N : Nets} {b : Bool} {w : Nets.Sample} {q : Site}
    {k n : ℕ} {h A M L d : ℝ} {u : Test} {R : Local.Region u}

private theorem radial_triangle (x y z : Point 2) :
    radius (x - z) ≤ radius (x - y) + radius (y - z) := by
  have e (v : Point 2) : radius v = ‖WithLp.toLp 2 v‖ := by
    simp [radius, EuclideanSpace.norm_eq]
  simp only [e,WithLp.toLp_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

private def center (N : Nets) (b : Bool) (w : Nets.Sample) (n : ℕ) (q : Site) : Point 2 :=
  (mesh n).val • N.point w (b,q)

private theorem nearest_center (N : Nets) (b : Bool) (w : Nets.Sample)
    (p : Point 2) (hn : 0 < n) (hℓ : N.length b = n*h) :
    ∃ q : Site, ‖p - center N b w n q‖ ≤ h := by
  let F := N.frame w.1 b
  let y := (mesh n).val⁻¹ • p
  let t := F.symm y - (Nets.side w b).1.1
  let q := Mesh.Root.nearest t
  have he : y - N.point w (b,q) = F (Mesh.Root.phase t) := by
    change y - F ((Nets.side w b).1.1 + Mesh.Root.embed (Mesh.Root.nearest t)) = _
    unfold Mesh.Root.phase t
    rw [sub_sub,map_sub,F.apply_symm_apply]
  have ht : ‖Mesh.Root.phase t‖ ≤ 1 := by
    have ht := Mesh.Root.norm_offset_le (Mesh.Root.phase t)
    rwa [Mesh.Root.offset,Set.indicator_of_mem (Mesh.Root.phase_mem _)] at ht
  have hl : ‖y - N.point w (b,q)‖ ≤ N.length b := by
    rw [he]
    have hl := N.length_pos b
    have hk : 0 < (N.k:ℝ) := Nat.cast_pos.mpr N.k_pos
    change ‖(N.length b / N.k) • Grid.turn w.1 (Mesh.Root.phase t)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,div_le_iff₀ hk]
    exact mul_le_mul_of_nonneg_left ((Grid.turn_le _ _).trans (by linarith only [ht,N.hk])) hl.le
  refine ⟨q,?_⟩
  have hu := mul_le_mul_of_nonneg_left hl (mesh n).property.le
  rw [Root.length_physical hn hℓ,← Real.norm_of_nonneg (mesh n).property.le,
    ← norm_smul,smul_sub,show (mesh n).val • y = p from
      smul_inv_smul₀ (mesh n).property.ne' p] at hu
  exact hu

private theorem included_radius (w : Nets.Sample) (q : Site) (hn : 0 < n)
    (hh : 0 < h) (hℓ : N.length b = n*h) (hM : 1 ≤ M) (j : Grid.Net.Index N.k M) :
    radius (center N b w n (q+j.val) - center N b w n q) ≤ 100 * (h * M) := by
  have hs := (Grid.Net.radial (by linarith [N.hk] : 1 ≤ (N.k:ℝ)) hM j.val w.1).mp j.property
  rw [center,center,← smul_sub,Root.point_difference,add_sub_cancel_left,smul_smul,
    Root.length_physical hn hℓ, Geometry.radius_smul hh.le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hs hh.le

private theorem contains (s : Root.Ready R n A h) (hw : Root.phaseIn b w)
    (hℓ : N.length b = n*h) (hd : 0 ≤ d) (p : Point 2) (hp : ‖p‖ ≤ d)
    (hq : ‖p - center N b w n q‖ ≤ h) :
    Root.Contains N.k (2 * depth A h) ((d+4)/h) q := by
  intro j
  have hh := s.spacing
  have hs : h ≤ h * depth A h := le_mul_of_one_le_right hh.le s.depth
  have hL : 1 ≤ (d+4)/h := (one_le_div hh).mpr (by linarith only [hd,hs,s.small])
  have hj := (Collision.norm_le_radius _).trans (included_radius w q s.positive hh hℓ
    (by linarith only [s.depth]) j)
  have hq' : ‖center N b w n q‖ ≤ h + d := by
    rw [norm_sub_rev] at hq
    exact (norm_le_norm_sub_add _ p).trans (add_le_add hq hp)
  have hj' := (norm_le_norm_sub_add (center N b w n (q+j.val))
    (center N b w n q)).trans (add_le_add hj hq')
  have hz : ‖center N b w n 0‖ ≤ h := by
    rw [center,norm_smul,Real.norm_of_nonneg (mesh n).property.le]
    exact (mul_le_mul_of_nonneg_left (hw.zero N) (mesh n).property.le).trans_eq
      (Root.length_physical s.positive hℓ)
  apply (Root.radial_position N b w hL _).mpr
  apply (mul_le_mul_iff_right₀ (mesh n).property).mp
  rw [← Geometry.radius_smul (mesh n).property.le, smul_sub, ← mul_assoc,
    Root.length_physical s.positive hℓ,
    show h * (100 * ((d+4)/h)) = 100 * (d+4) by field_simp]
  refine (Collision.Ring.radius_le_two_norm _).trans
    ((mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hj' hz)) zero_le_two).trans ?_)
  linarith only [hd,s.small,hs]

private def retain (f : Root.Contains k M L q) :
    (Grid.Net.Index k M ⊕ Fin 2) ↪ (Grid.Net.Index k L ⊕ Fin 2) where
  toFun := Sum.elim f.labels Sum.inr
  inj' := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (f.labels.injective he)
    · exact (f.avoids i j he).elim
    · exact (f.avoids j i he.symm).elim
    · exact congrArg Sum.inr (Sum.inr.inj he)

theorem crop (ν : Grid.Law) (z : Spacing → Spacing) (W : Grid.Window)
    (c : ℝ) (x y : Point 2) (s : Root.Ready R n A h)
    (hw : Root.phaseIn b w) (hℓ : N.length b = n*h) (hd : 0 ≤ d)
    (j : Grid.Net.Index N.k ((d+4)/h) ⊕ Fin 2)
    (hj : ‖(Root.markedTable N b w W ν z n h ((d+4)/h) c x y).pos j‖ ≤ d) :
    let M := depth A h
    let L := (d+4)/h
    let T := Root.markedTable N b w W ν z n h L c x y
    ∃ (e : (Grid.Net.Index N.k (2*M) ⊕ Fin 2) ↪ (Grid.Net.Index N.k L ⊕ Fin 2))
      (i : Grid.Net.Index N.k (2*M) ⊕ Fin 2), e i = j ∧
      (∀ a : Fin 2, e (.inr a) = .inr a) ∧
      (∀ a : Grid.Net.Index N.k (2*M), ∃ p, e (.inl a) = .inl p) ∧
      ∀ t, radius (T.pos t - T.pos j) ≤ 100 * (h*M) → t ∈ Set.range e := by
  intro M L T
  obtain ⟨q,hq⟩ := nearest_center N b w (T.pos j) s.positive hℓ
  have f := contains s hw hℓ hd (T.pos j) hj hq
  have hd' : 1 ≤ M := s.depth
  have hs := le_mul_of_one_le_right s.spacing.le hd'
  have hc (t) (ht : radius (T.pos t - T.pos j) ≤ 100 * (h*M)) :
      t ∈ Set.range (retain f) := by
    rcases t with a|a
    · have he : radius (T.pos (.inl a) - center N b w n q) ≤ 100 * (h * (2*M)) := by
        refine (radial_triangle _ (T.pos j) _).trans ?_
        have hq' : radius (T.pos j - center N b w n q) ≤ 2 * h :=
          (Collision.Ring.radius_le_two_norm _).trans
          (mul_le_mul_of_nonneg_left hq zero_le_two)
        linarith only [ht,hq',hs,s.spacing]
      obtain ⟨u,hu⟩ := f.near s.positive s.spacing hℓ (by linarith only [s.depth]) (w := w) a he
      exact ⟨.inl u,hu⟩
    · exact ⟨.inr a,rfl⟩
  have hm : 0 < M := zero_lt_one.trans_le hd'
  have hzero : radius (T.pos j - T.pos j) ≤ 100 * (h*M) := by
    rw [sub_self,show radius (0 : Point 2) = 0 by simp [radius]]
    exact mul_nonneg (by norm_num) (mul_pos s.spacing hm).le
  obtain ⟨i,hi⟩ := hc j hzero
  exact ⟨retain f,i,hi,fun _ => rfl,fun a => ⟨⟨q+a.val,f a⟩,rfl⟩,hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus
end
