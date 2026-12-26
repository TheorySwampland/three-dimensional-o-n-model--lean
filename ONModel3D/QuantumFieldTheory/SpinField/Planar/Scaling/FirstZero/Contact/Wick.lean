module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Pull

/-! Distinguish the first positive insertion by its label, even if it
coincides with another test. Its smaller pairing bound then enters
exactly once. Inversion preserves all the pairing prices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact

open Critical Collision Ball

variable {μ : FieldLaw 2} {f : RealTest} {P N : List RealTest}
    {h r Δ a C : ℝ} {T : RealTest →ₗ[ℝ] RealTest}

private theorem labels (hp : Windows P) : ∃ p : List Label, p.map Subtype.val = P := by
  refine ⟨P.attach.map (fun x => ⟨x.val,hp x.val x.property⟩), ?_⟩
  rw [List.map_map]
  exact List.attach_map_subtype_val P

theorem wick (hm : RegularLaw μ) (hf : Window f) (hp : Windows P) (hn : Windows N)
    (ha : 0 ≤ a) (hc : a ≤ C) (hr : Row μ f N a) (hb : Bound μ P N C) :
    ‖moment μ (f :: P) N‖ ≤ ((P.length+1).factorial : ℝ) * (a * C ^ P.length) := by
  obtain ⟨p,rfl⟩ := labels hp
  obtain ⟨n,rfl⟩ := labels hn
  let u (x : Option Label) : Label := x.getD ⟨f,hf⟩
  let w (x : Option Label) : ℝ := x.elim a (fun _ => C)
  have hw : 0 ≤ w := by
    rintro (_ | x)
    · exact ha
    · exact ha.trans hc
  have hrow : ∀ x ∈ none :: p.map some, ∀ y ∈ n.map some,
      (table μ ([x].map u) ([y].map u)).re ≤ w x := by
    intro x hx y hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    have hv' : v.val ∈ n.map Subtype.val := List.mem_map_of_mem hv
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (Complex.re_le_norm _).trans (hr _ hv')
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    exact (Complex.re_le_norm _).trans (hb g.val (List.mem_map_of_mem hg) _ hv')
  have hmap (s : List Label) : (s.map some).map u = s := by
    rw [List.map_map]
    exact List.map_id _
  have hwmap : (p.map some).map w = List.replicate p.length C := by
    rw [List.map_map]
    exact List.map_const'
  have h := (hm.stable.pullPair u u).row_bound (none :: p.map some) (n.map some) w hw hrow
  rw [List.map_cons, hmap, hmap, List.length_cons, List.length_map, List.map_cons,
    List.prod_cons, hwmap, List.prod_replicate] at h
  rw [List.length_map]
  exact h

theorem wick_diff (hm : RegularLaw μ) (hs : Shape h r) (ht : Acts Δ T)
    (hu : UnitCovariance μ Δ) (hf : Local.Inside (axialBall h r) f)
    (hp : Within (axialBall h r) P) (hn : Within (axialBall h r) N)
    (ha : 0 ≤ a) (hc : a ≤ C) (hr : Row μ f N a) (hb : Bound μ P N C) :
    ‖diff μ T (f :: P) N‖ ≤ 2 * (((P.length+1).factorial : ℝ) * (a * C ^ P.length)) := by
  have maps {L : List RealTest} (hl : Within (axialBall h r) L) : Windows (L.map T) := by
    intro u hu
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
    exact (ht.inside hs (hl g hg)).1
  have row {p : RealTest} {b : ℝ} (hi : Local.Inside (axialBall h r) p)
      (hr : Row μ p N b) : Row μ (T p) (N.map T) b := by
    intro u hu'
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu'
    exact (ht.price_eq hu (hs.good hi) (hs.good (hn g hg))).symm.trans_le (hr g hg)
  have bound : Bound μ (P.map T) (N.map T) C := by
    intro u hu'
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu'
    exact row (hp g hg) (hb g hg)
  have hm' := wick hm (ht.inside hs hf).1 (maps hp) (maps hn) ha hc (row hf hr) bound
  rw [List.length_map] at hm'
  rw [diff, List.map_cons, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (wick hm hf.1 hp.windows hn.windows ha hc hr hb) hm')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact
